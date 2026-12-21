"""Encode the SQL measurements, event traces and scoped eligibility history for Lean."""
from contextlib import closing
import json
from pathlib import Path
import sqlite3

from knowledge_proofs import boolean, identify, literal, read, revalidation, sha
from repair_proofs import encode_replays
from store_proofs import number, operation, row

DIRECTIONS = [("research", "prior-use", "Research", "Prioruse", ".science", ".commercial"),
              ("prior-use", "research", "Prioruse", "Research", ".commercial", ".science")]


def program(policy):
    names = policy["vetoes"]
    if not set(names) <= {"moved", "later", "spent", "approved", "reopened"}:
        raise ValueError("unknown veto")
    return "⟨[" + ", ".join("." + v for v in names) + "], " + boolean(policy["immediate"]) + "⟩"


def generate(directory: Path):
    data = read(directory / "manifest.json")
    lines = ["import StructuralReplay", "import Tests.SemanticTransfer",
             "set_option warningAsError true", "set_option maxRecDepth 4096",
             "set_option maxHeartbeats 24000000",
             "open Assurance Assurance.Revalidation Assurance.Knowledge KnowledgeTransfer",
             "open StoreConformance TransactionRepairs SemanticReview",
             "namespace SemanticReplay"]
    proofs = ["Assurance.SemanticTransfer.checked", "Assurance.SemanticTransfer.agreement"]
    apps = []
    directional = {}
    for target, _, label, origin, dst, src in DIRECTIONS:
        info = data["profiles"][target]
        lines.append(f"namespace To{label}")
        good, outputs, links = {}, [], []
        for i, out in enumerate(info["outputs"]):
            actual = read(directory / out["observations"])
            traces = []
            if out["full"]:
                if out["schedules"] != list(range(696)):
                    raise ValueError("missing schedule")
                good[i] = {"profiles": {target: actual}}
            else:
                if not out["schedules"]:
                    raise ValueError("missing counterexample")
                for sid, r in zip(out["schedules"], actual["runs"], strict=True):
                    edges = []
                    for k in r["edges"]:
                        a, op, b = actual["edges"][k]
                        states = actual["states"]
                        edges.append(f"({row(states[a])}, {operation(op)}, {row(states[b])})")
                    traces.append(f"({number(sid)}, [{', '.join(edges)}])")
            outputs.append("⟨" + program(out["program"]) + ", [" + ", ".join(traces) + "]⟩")
        lines.extend(encode_replays(target, sorted(good), good))
        directional[target] = []
        for i, m in enumerate(info["matches"]):
            if m["trial"] != i:
                raise ValueError("misordered trials")
            sql = "(" + ", ".join(map(literal, m["sql"])) + ")"
            values = ", ".join(map(boolean, m["values"]))
            extra = target+"-publication" in m["deps"]
            directional[target].append([i, m["slot"], extra])
            links.append(f"⟨{sql}, [{values}], {number(m['slot'])}, {boolean(extra)}⟩")
            apps.append(dict(id=m["application"], target=target, link=[i, m["slot"], extra],
                             dependencies=m["deps"]))
        lines.extend(["def outputs : List SemanticReview.Candidate := [\n  " + ",\n  ".join(outputs) + "]",
                      "def matchesFound : List SemanticReview.Match := [\n  " + ",\n  ".join(links) + "]",
                      f"theorem verified : SemanticReview.validate {src} {dst} Derived{origin}.trials "
                      "matchesFound outputs fresh = true := by decide +kernel", f"end To{label}"])
        proofs.append("To" + label + ".verified")
    revalidation(dict(**data, applications=apps, directional=directional),
                 lines, proofs, shared="contract", catalog="-catalog", adapter="-stream")
    lines += ["run_cmd Lean.Elab.Command.liftTermElabM do",
              "  for thm in [" + ", ".join("``" + p for p in proofs) + "] do",
              "    Assurance.Language.auditAxioms thm", "end SemanticReplay", ""]
    path = directory / "SemanticReplay.lean"
    path.write_text("\n".join(lines), encoding="utf-8")
    return path


def release(directory, source, data):
    """Bind each checked link to its original registry entry, program and observed destination."""
    original = source / "knowledge.sqlite"
    if sha(original) != read(source / "validation.json")["sha256"][original.name]:
        raise ValueError("source registry changed")
    binding = identify([sha(directory / "manifest.json"), sha(directory / "SemanticReplay.lean"),
                        sha(source.parent / "structural" / "StructuralReplay.lean"), sha(original)])
    with closing(sqlite3.connect(original.resolve().as_uri()+"?mode=ro", uri=True)) as src, \
            closing(sqlite3.connect(directory / "semantic.sqlite")) as db, db:
        db.execute("BEGIN IMMEDIATE")
        originals = {k: json.loads(v) for k, v in src.execute("SELECT id,body FROM discovery")}
        records = {k: json.loads(v) for k, v in db.execute("SELECT id,body FROM discovery")}
        if any(identify(v) != k for k, v in records.items()):
            raise ValueError("modified discovery")
        checkpoints = list(db.execute("SELECT body,hash FROM checkpoint ORDER BY seq"))
        for (body, key), s in zip(checkpoints, data["snapshots"], strict=True):
            if json.loads(body) != s or identify(s) != key:
                raise ValueError("checkpoint mismatch")
        active = set(data["snapshots"][-1]["active"])
        pending = {k: (a, b, json.loads(p), bool(on)) for k, a, b, p, on in
                   db.execute("SELECT id,src,dst,manifest,active FROM application")}
        for target, origin, *_ in DIRECTIONS:
            info = data["profiles"][target]
            for slot, out in enumerate(info["outputs"]):
                dst = records[out["destination"]]
                if (dst["profile"] != target or dst["implementation"] != "event-stream"
                        or dst["program"] != out["program"] or out["observations"] != f"{target}-{slot}.json"
                        or dst["proof"] != identify(read(directory / out["observations"]))
                        or dst["finding"] != dict(kind="bounded" if out["full"] else "counterexample",
                                                  schedules=out["schedules"])):
                    raise ValueError("wrong destination")
            for m in info["matches"]:
                a = records[m["source"]]
                key = m["application"]
                destination = info["outputs"][m["slot"]]["destination"]
                b = records[destination]
                pins = [identify(data["pins"][k]) for k in m["deps"]]
                index = {p for p, in db.execute("SELECT pin FROM dependency WHERE application=?", (key,))}
                if (a != dict(**originals[a["original"]], original=a["original"], implementation="relational",
                              behavior=dict(version="review-inputs-42-v1", values=m["values"]))
                        or a["profile"] != origin or a["trial"] != m["trial"] or a["sql"] != m["sql"]
                        or any(a[k] != b[k] for k in ("contract", "workspace", "behavior"))
                        or identify([m["source"], destination, pins]) != key or index != set(pins)
                        or pending.pop(key) != (m["source"], destination, pins, key in active)):
                    raise ValueError("invalid semantic application")
        if pending:
            raise ValueError("unchecked application")
        db.execute("UPDATE application SET proof=?", (binding,))
    return binding


def summarize(directory: Path, source: Path):
    data = read(directory / "manifest.json")
    lines = ["# From relational SQL to append-only events", "",
             "Each row counts source findings and distinct target programs separately. "
             "A passing program requires 696 controlled histories and eight live races.", "",
             "| Destination | Source trials | Rejections | Bounded passes | Failing policies | Passing policies |",
             "| --- | ---: | ---: | ---: | ---: | ---: |"]
    summary = {}
    for target, info in data["profiles"].items():
        outputs = info["outputs"]
        matches = info["matches"]
        passing = sum(out["full"] for out in outputs)
        count = sum(outputs[m["slot"]]["full"] for m in matches)
        failed = sum(len(o["schedules"]) for o in outputs if not o["full"])
        if (len(matches), count, len(outputs), passing, failed) != (113, 19, 34, 4, 30):
            raise ValueError("semantic coverage changed")
        summary[target] = dict(transfers=len(matches), rejected=len(matches)-count, bounded=count,
                               policies=len(outputs), counterexamples=failed, passing=passing,
                               controlled=696*passing, races=8*passing)
        lines.append(f"| {target} | {len(matches)} | {len(matches)-count} | {count} | "
                     f"{len(outputs)-passing} | {passing} |")
    lines += ["", "| Tick | Rechecked | Suspended | Activated | Active |", "| ---: | ---: | ---: | ---: | ---: |"]
    for s in data["snapshots"]:
        lines.append(f"| {s['tick']} | {len(s['touched'])} | {len(s['reopened'])} | "
                     f"{len(s['restored'])} | {len(s['active'])} |")
    if [len(s["active"]) for s in data["snapshots"]] != [226, 177, 226, 113]:
        raise ValueError("unexpected pin transitions")
    lines += ["", "The theorem covers the 42 supplied observations and recovered histories. "
              "SQL measurement and event collection are external inputs. No claim approval is transferred.", "",
              "[Manifest](manifest.json) · [Lean replay](SemanticReplay.lean) · [Hashes](validation.json)", ""]
    binding = release(directory, source, data)
    (directory / "report.md").write_text("\n".join(lines), encoding="utf-8")
    files = ["manifest.json", "semantic.sqlite", "SemanticReplay.lean", "report.md"]
    files.extend(o["observations"] for info in data["profiles"].values() for o in info["outputs"])
    validation = dict(kernelChecked=["AssuranceLean.SemanticTransfer", "Tests.SemanticTransfer",
                                     "StructuralReplay", "SemanticReplay"], profiles=summary, binding=binding,
                      sha256={f: sha(directory / f) for f in files})
    (directory / "validation.json").write_text(json.dumps(validation, indent=2) + "\n", encoding="utf-8")
    return summary
