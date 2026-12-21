"""Generate the cross-profile proof and check every dependency transition."""
from collections import defaultdict
import hashlib
import json
from pathlib import Path
import sqlite3

from store_proofs import number


def read(path):
    return json.loads(path.read_bytes())


def literal(text):
    if not text.isascii() or not text.isprintable():
        raise ValueError("invalid identifier")
    return json.dumps(text)


def boolean(v):
    if type(v) is not bool:
        raise ValueError("expected boolean")
    return str(v).lower()


def generate(directory: Path):
    data = read(directory / "manifest.json")
    links = [f"({number(i)}, {number(j)}, {boolean(extra)})" for i, j, extra in data["links"]]
    lines = ["import StructuralReplay", "import Tests.KnowledgeTransfer",
             "set_option warningAsError true", "set_option maxRecDepth 4096",
             "set_option maxHeartbeats 24000000",
             "open Assurance Assurance.Revalidation Assurance.Knowledge KnowledgeTransfer",
             "namespace KnowledgeReplay",
             "def links : List Link := [" + ", ".join(links) + "]",
             "theorem transfers : verified DerivedResearch.trials DerivedPrioruse.trials links = true := by decide +kernel",
             "theorem patches : repairs DerivedResearch.searches = repairs DerivedPrioruse.searches := by decide +kernel"]
    proofs = ["transfers", "patches"]
    revalidation(data, lines, proofs)
    lines += ["run_cmd Lean.Elab.Command.liftTermElabM do",
              "  for thm in [" + ", ".join("``" + p for p in proofs) + "] do",
              "    Assurance.Language.auditAxioms thm", "end KnowledgeReplay", ""]
    path = directory / "KnowledgeReplay.lean"
    path.write_text("\n".join(lines), encoding="utf-8")
    return path


def revalidation(data, lines, proofs, *, shared="shared", catalog="-source", adapter="-adapter"):
    pins = {}

    def pin(p):
        fields = [literal(p[k]) for k in ("workspace", "profile", "subject", "predicate", "source")]
        fields.extend([number(p["revision"]), literal(p["artifact"])])
        text = "⟨" + ", ".join(fields) + "⟩"
        if text not in pins:
            pins[text] = f"p{len(pins)}"
            lines.append(f"def {pins[text]} : Pin := {text}")
        return pins[text]

    names = {k: pin(p) for k, p in data["pins"].items()}
    events = []
    for i, s in enumerate(data["snapshots"]):
        if s["facts"][:len(events)] != events:
            raise ValueError("historical facts changed")
        for f in s["facts"][len(events):]:
            events.append(f)
            if f["kind"] not in ("support", "challenge", "retire") or f["seq"] != len(events):
                raise ValueError("invalid fact")
            lines.append(f"def f{len(events)} : Fact := ⟨{pin(f['pin'])}, {len(events)}, .{f['kind']}, "
                         f"{number(f['start'])}, {number(f['expiry'])}⟩")
        facts = ", ".join(f"f{k+1}" for k in range(len(events)))
        lines.append(f"def s{i} : Snapshot := ⟨{len(events)}, {number(s['tick'])}, [{facts}]⟩")

    cohorts = defaultdict(list)
    apps = data["applications"]
    universe = {a["id"] for a in apps}
    if len(universe) != len(apps):
        raise ValueError("duplicate application")
    for a in apps:
        cohorts[a["target"], a["link"][2]].append(a)
    old = set()
    for s in data["snapshots"]:
        active = set(s["active"])
        if (not (active | set(s["touched"])) <= universe or s["restored"] != sorted(active-old)
                or s["reopened"] != sorted(old-active)):
            raise ValueError("invalid revalidation delta")
        old = active

    for n, (target, source) in enumerate([("research", "prior-use"), ("prior-use", "research")]):
        for extra in (False, True):
            group = cohorts[target, extra]
            deps = [shared, source+catalog, target+adapter]
            if extra:
                deps.append(target+"-publication")
            links = data["directional"][target] if "directional" in data else data["links"]
            if (sorted(a["link"] for a in group) != [l for l in links if l[2] == extra]
                    or any(a["dependencies"] != deps for a in group)):
                raise ValueError("wrong dependency assignment")
            args = " ".join(names[k] for k in [*deps[:3], target+"-publication"])
            timeline = []
            for i, s in enumerate(data["snapshots"]):
                values = {(a["id"] in s["active"], a["id"] in s["touched"]) for a in group}
                if len(values) != 1:
                    raise ValueError("partial cohort update")
                active, touched = values.pop()
                timeline.append(f"(s{i}, {boolean(active)}, {boolean(touched)})")
            name = f"revalidate{n}_{int(extra)}"
            proofs.append(name)
            lines.append(f"theorem {name} : agree (dependencies {args} {boolean(extra)}) "
                         f"[{', '.join(timeline)}] = true := by decide +kernel")
    proofs += ["DerivedResearch.results", "DerivedPrioruse.results", "DerivedResearch.optimal",
               "DerivedPrioruse.optimal", "Assurance.Transfer.refresh_eq_full", "Assurance.Transfer.blocked"]


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def identify(value):
    raw = json.dumps(value, ensure_ascii=True, sort_keys=True, separators=(",", ":")).encode()
    return hashlib.sha256(raw).hexdigest()


def release(directory, structural, data):
    """Only called after compilation and kernel replay. Bind the exact checked batch."""
    db = sqlite3.connect(directory / "knowledge.sqlite")
    binding = identify([sha(directory / "manifest.json"), sha(directory / "KnowledgeReplay.lean"),
                        sha(structural / "StructuralReplay.lean")])
    try:
        with db:
            db.execute("BEGIN IMMEDIATE")
            records = {}
            for key, body in db.execute("SELECT id,body FROM discovery"):
                record = json.loads(body)
                if (identify(record) != key or record["proof"]["module"] != sha(structural / "StructuralReplay.lean")
                        or record["proof"]["catalog"] != sha(structural / (record["profile"]+".json"))):
                    raise ValueError("discovery has changed")
                records[key] = record
            checks = list(db.execute("SELECT body,hash FROM checkpoint ORDER BY seq"))
            # The report adds a human-readable event label after persistence.
            expected = [{k: v for k, v in s.items() if k != "label"} for s in data["snapshots"]]
            if (len(checks) != len(expected) or any(json.loads(body) != snap or identify(snap) != key
                    for (body, key), snap in zip(checks, expected))):
                raise ValueError("checkpoint mismatch")
            active = set(data["snapshots"][-1]["active"])
            if len(data["applications"]) != db.execute("SELECT count(*) FROM application").fetchone()[0]:
                raise ValueError("unexpected applications")
            catalogs = {n: read(structural / (n+".json"))["trials"] for n in ["research", "prior-use"]}
            for a in data["applications"]:
                src, dst = a["source"], a["destination"]
                row = db.execute("SELECT src,dst,manifest,active FROM application WHERE id=?", (a["id"],)).fetchone()
                deps = [identify(data["pins"][k]) for k in a["dependencies"]]
                index = {p for p, in db.execute("SELECT pin FROM dependency WHERE application=?", (a["id"],))}
                if (not row or row[:2] != (src, dst) or json.loads(row[2]) != deps or index != set(deps)
                        or bool(row[3]) != (a["id"] in active) or identify([src, dst, deps]) != a["id"]):
                    raise ValueError("changed application")
                if records[dst]["profile"] != a["target"] or records[src]["profile"] == a["target"]:
                    raise ValueError("wrong transfer direction")
                for record in (records[src], records[dst]):
                    name = record["profile"]
                    i = a["link"][0 if name == "research" else 1]
                    t = catalogs[name][i]
                    if record["trial"] != i or record["sql"] != [t["commit"], t["publish"]]:
                        raise ValueError("transfer does not match checked trial")
            db.execute("UPDATE application SET proof=?", (binding,))
    finally:
        db.close()
    return binding


def summarize(directory: Path, structural: Path):
    data = read(directory / "manifest.json")
    lines = ["# Reusing verified transaction findings", "",
             "The registry matched exact SQL under a shared review contract in one synthetic workspace. "
             "Each imported counterexample ran against the receiving profile. Each passing result required "
             "the receiving profile's own checked workload. The transferred knowledge describes behavior. "
             "It grants no authority to approve a research or commercial claim.", "",
             "| Destination | Matched | Counterexamples replayed | Bounded passes | Minimum repairs |",
             "| --- | ---: | ---: | ---: | ---: |"]
    summary = {}
    for target, title in [("research", "Research"), ("prior-use", "Prior commercial use")]:
        catalog = read(structural / f"{target}.json")
        count = sum(a["target"] == target for a in data["applications"])
        failed = sum("reject" in t for t in catalog["trials"])
        repairs = sum(len(case["winners"]) for case in catalog["cases"])
        if (count, failed, repairs) != (113, 94, 25):
            raise ValueError("transfer coverage changed")
        # The original search executes each entire probe batch. When a new
        # failure is found outside that batch it has already run the full suite.
        probes = list(read(structural.parent / "variants" / "findings.json")["profiles"][target]["minimum"])
        cold, races = 0, 0
        for trial in catalog["trials"]:
            if "reject" in trial:
                cold += len(probes)
                sid = trial["reject"]["schedule"]
                if sid not in probes:
                    cold += 696
                    races += 8
                    probes.append(sid)
        if probes != catalog["probes"]:
            raise ValueError("cannot reconstruct search probes")
        summary[target] = dict(matched=count, counterexamples=failed, bounded=count-failed, repairs=repairs,
                               coldRejectedSchedules=cold, coldRejectedRaces=races, importedSchedules=failed)
        lines.append(f"| {title} | {count} | {failed} | {count-failed} | {repairs} |")
    lines += ["", "## Work to reproduce rejected candidates", "",
              "Cold counts reconstruct the original search batches from the trial order. "
              "Imported counts are fresh executions of the stored counterexamples. "
              "Both full profile searches still run as controls. This comparison excludes passing "
              "candidates, proof checking and registry overhead.", "",
              "| Destination | Original schedules | Original live races | Imported schedules |",
              "| --- | ---: | ---: | ---: |"]
    for name, r in summary.items():
        lines.append(f"| {name} | {r['coldRejectedSchedules']} | {r['coldRejectedRaces']} | "
                     f"{r['importedSchedules']} |")
    lines += ["", "## Dependency replay", "",
              "The publication binding covers 30 failures involving same-value republication and all 19 "
              "passing pairs in each destination. A historical proof survives suspension of a use.", "",
              "| Tick | Change | Rechecked | Suspended | Activated | Active |",
              "| ---: | --- | ---: | ---: | ---: | ---: |"]
    for s in data["snapshots"]:
        lines.append(f"| {s['tick']} | {s['label']} | {len(s['touched'])} | {len(s['reopened'])} | "
                     f"{len(s['restored'])} | {len(s['active'])} |")
    if [len(s["active"]) for s in data["snapshots"]] != [226,177,177,226,177,226,113,226,0,226,177,177]:
        raise ValueError("unexpected eligibility history")
    lines += ["", "The final 49 applications remain suspended. Support for a different revision cannot "
              "satisfy an old dependency. Rebinding requires a fresh check.", "",
              "[Manifest](manifest.json) · [Lean replay](KnowledgeReplay.lean) · [Hashes](validation.json)", ""]
    binding = release(directory, structural, data)
    (directory / "report.md").write_text("\n".join(lines), encoding="utf-8")
    files = ["manifest.json", "knowledge.sqlite", "KnowledgeReplay.lean", "report.md"]
    validation = dict(kernelChecked=["AssuranceLean.Knowledge", "AssuranceLean.Transfer", "Tests.KnowledgeTransfer",
                                     "StructuralReplay", "KnowledgeReplay"], profiles=summary, binding=binding,
                      sha256={name: sha(directory / name) for name in files})
    (directory / "validation.json").write_text(json.dumps(validation, indent=2) + "\n", encoding="utf-8")
    return summary
