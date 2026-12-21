"""Bind structural SQL edits to the original faults and new SQLite histories."""
import hashlib
import json
from pathlib import Path

from repair_proofs import encode_replays
from store_proofs import CLAIMS, number, operation, row


def literal(s):
    if not s.isascii() or not s.isprintable():
        raise ValueError("unexpected SQL literal")
    return json.dumps(s)


def numbers(xs):
    return "[" + ", ".join(map(number, xs)) + "]"


def encode_search(case):
    parts = ", ".join(map(literal, case["parts"]))
    edits = []
    for e in case["edits"]:
        w = e["witness"]
        if e["site"] not in {"predicate", "assignment", "conflict"} or w["fault"] not in {
                "unsupported", "stale", "overwritten"}:
            raise ValueError("unrecognized edit or failure")
        edits.append(f"⟨.{e['site']}, {literal(e['sql'])}, {number(w['schedule'])}, "
                     f"{number(w['step'])}, .{w['fault']}⟩")
    tests = [f"({numbers(t['edits'])}, {number(t['trial'])})" for t in case["tests"]]
    winners = ", ".join(map(numbers, case["winners"]))
    return (f"⟨{number(case['source'])}, ⟨{parts}⟩, [{', '.join(edits)}], "
            f"{number(case['cost'])}, [{', '.join(tests)}], [{winners}]⟩")


def encode_trials(name, trials, directory):
    observations, edges, entries = {}, {}, []
    for i, trial in enumerate(trials):
        sql = f"({literal(trial['commit'])}, {literal(trial['publish'])})"
        if "reject" in trial:
            r = trial["reject"]
            refs = []
            for a, op, b in r["trace"]:
                edge = f"({row(a)}, {operation(op)}, {row(b)})"
                refs.append("badEdge" + str(edges.setdefault(edge, len(edges))))
            result = f"some ⟨{number(r['schedule'])}, {number(r['step'])}, [{', '.join(refs)}]⟩"
        else:
            if trial["file"] != f"{name}-{i}.json":
                raise ValueError("wrong replay target")
            data = json.loads((directory / trial["file"]).read_bytes())
            observations[i] = dict(profiles={name: data})
            result = "none"
        entries.append(f"⟨{sql}, {result}⟩")
    lines = [f"def badEdge{i} : Edge := {text}" for text, i in edges.items()]
    lines.append("def trials : List Trial := [\n  " + ",\n  ".join(entries) + "]")
    return lines + encode_replays(name, sorted(observations), observations)


def generate(directory: Path):
    lines = ["import VariantReplay", "import Tests.StructuralRepairs", "",
             "set_option warningAsError true", "set_option maxRecDepth 4096",
             "set_option maxHeartbeats 24000000",
             "open ClaimExamples StoreConformance TransactionRepairs StructuralRepairs", ""]
    for name, claim in CLAIMS.items():
        data = json.loads((directory / f"{name}.json").read_bytes())
        namespace = "Derived" + claim.capitalize()
        lines.append("namespace " + namespace)
        lines.extend(encode_trials(name, data["trials"], directory))
        lines += ["def searches : List Search := [\n  " +
                  ",\n  ".join(map(encode_search, data["cases"])) + "]",
                  f"theorem results : evidence {claim} trials fresh = true := by decide +kernel",
                  f"theorem optimal : checked SQL{claim.capitalize()}.matrix trials searches = true := by decide +kernel",
                  "run_cmd Lean.Elab.Command.liftTermElabM do",
                  "  Assurance.Language.auditAxioms ``results",
                  "  Assurance.Language.auditAxioms ``optimal",
                  "end " + namespace, ""]
    path = directory / "StructuralReplay.lean"
    path.write_text("\n".join(lines), encoding="utf-8")
    return path


def summarize(directory: Path, variants: Path):
    summary = {}
    findings = json.loads((variants / "findings.json").read_bytes())
    lines = ["# Repairs derived from failed transactions", "",
             "Each edit adds a predicate, replaces a conflict action or restores an assignment. "
             "Each row lists all minimum combinations. Trial numbers are local to each profile. "
             "The trial files contain the fresh observations. Schedule numbers start at zero and steps at one.", ""]
    for name, title in [("research", "Research"), ("prior-use", "Prior commercial use")]:
        data = json.loads((directory / f"{name}.json").read_bytes())
        cases, trials = data["cases"], data["trials"]
        accepted = sum("file" in t for t in trials)
        winners = sum(len(c["winners"]) for c in cases)
        attempted = sum(len(c["tests"]) for c in cases)
        if (len(cases), attempted, len(trials), accepted, winners) != (13, 143, 113, 19, 25):
            raise ValueError("structural benchmark changed")
        if data["probes"] != [7, 678, 683]:
            raise ValueError("expected the fresh-reader counterexample")
        summary[name] = dict(sources=len(cases), subsets=attempted, distinctSQL=len(trials),
                             rejected=len(trials)-accepted, accepted=accepted, minimumRepairs=winners,
                             controlled=accepted*696, live=accepted*8, probes=data["probes"])
        lines += [f"## {title}", "", f"The search tried {attempted} edit subsets across {len(cases)} sources "
                  f"and found {winners} minimum repairs. Of {len(trials)} distinct SQL pairs, "
                  f"{accepted} matched every scheduled transition and passed the live replays.", "",
                  "| Source | Minimum cost | Subsets tried | All minimum edit sets and trials |",
                  "| --- | ---: | ---: | --- |"]
        for case in cases:
            alternatives = []
            for test in case["tests"]:
                if test["edits"] in case["winners"]:
                    fragments = " + ".join("`" + case["edits"][i]["sql"] + "`" for i in test["edits"])
                    j = test["trial"]
                    alternatives.append(f"{fragments} → [{j}]({trials[j]['file']})")
            lines.append(f"| {case['source']:02d} | {case['cost']} | {len(case['tests'])} | "
                         f"{'<br>or '.join(alternatives)} |")
        learned = data["probes"][len(findings["profiles"][name]["minimum"]):]
        lines += ["", "### Counterexamples added during search", ""]
        for sid in learned:
            rejected = [(j, t["reject"]["step"]) for j, t in enumerate(trials)
                        if t.get("reject", {}).get("schedule") == sid]
            lines += [f"Schedule {sid} rejected {len(rejected)} candidates. " +
                      " → ".join(findings["schedules"][sid]), "",
                      "The literal revision guard blocked Alice's valid commit after a fresh read. "
                      f"See trial {rejected[0][0]}, step {rejected[0][1]} in [{name}.json]({name}.json).", ""]
        lines += ["### Where each edit came from", "",
                  "| Source | Fault | Schedule and step | Site | Fragment | Reason |",
                  "| --- | --- | --- | --- | --- | --- |"]
        for case in cases:
            for edit in case["edits"]:
                w = edit["witness"]
                lines.append(f"| {case['source']:02d} | {w['fault']} | {w['schedule']}, step {w['step']} | "
                             f"{edit['site']} | `{edit['sql']}` | {edit['reason']} |")
        lines.append("")
    lines += ["Lean checked minimality within the supplied edit lists and the observations for this workload. "
              "SQL parsing, execution and faithful export remain host assumptions.", "",
              "[Lean replay](StructuralReplay.lean) · [Validation](validation.json) · "
              "[Original histories](../variants/report.md)", ""]
    (directory / "report.md").write_text("\n".join(lines), encoding="utf-8")
    files = [*sorted(directory.glob("*.json")), directory / "StructuralReplay.lean", directory / "report.md"]
    validation = dict(kernelChecked=["Tests.StructuralRepairs", "VariantReplay", "StructuralReplay"],
                      profiles=summary, sha256={f.name: hashlib.sha256(f.read_bytes()).hexdigest() for f in files},
                      inputs={f: hashlib.sha256((variants / f).read_bytes()).hexdigest()
                              for f in ["VariantReplay.lean", "findings.json", "work.json"]})
    (directory / "validation.json").write_text(json.dumps(validation, indent=2) + "\n", encoding="utf-8")
    return summary
