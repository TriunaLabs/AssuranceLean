"""Rank only the verified minimum edit sets. Lean rechecks the decision and target."""
from collections import Counter
import json
from pathlib import Path

from knowledge_proofs import identify, literal, read, sha
from semantic_proofs import program
from store_proofs import number
from universal_proofs import parse_query
from universal_repair_proofs import EDITS, PROFILES

CRITERIA = ["duplicate receipt risk", "added guard dependencies", "modeled guard work", "structural complexity"]
WORKLOAD = [(True, "pending", False), (False, "pending", False),
            (True, "approved", True), (False, "reopened", False)]


def describe(target):
    if isinstance(target, list):
        # Only the separate defective control has this ceiling. A winner
        # must be expressible by the original fragment.
        join, filters, preserve, _ = parse_query(target)
        tests = (["current"] if join else []) + filters + ["preserve" if preserve else "overwrite"]
        complexity = len(filters) + (0 if preserve else 2)
    else:
        tests = target["vetoes"]
        complexity = len(tests)
    fields = set()
    for test in tests:
        if test in ("current", "initial", "moved", "later"):
            fields.add("revision")
        elif test in ("pending", "unapproved", "approved", "reopened"):
            fields.add("phase")
        elif test in ("unspent", "spent"):
            fields.add("receipt")
        elif test not in ("preserve", "overwrite"):
            raise ValueError("unknown guard")
    return tests, complexity, fields


def evaluate(tests, same, phase, spent):
    # The ticket is present and the current revision is one.
    veto = dict(current=not same, moved=not same, initial=True, later=True,
                spent=spent, unspent=spent, approved=phase == "approved",
                unapproved=phase == "approved", pending=phase != "pending",
                reopened=phase == "reopened", preserve=spent, overwrite=False)
    work = 0
    for test in tests:
        work += 2 if test == "unspent" else 1
        if veto[test]:
            return False, work
    return True, work


def choose(case, programs):
    original = case["source"]
    if isinstance(original, list) and " AND c.current<=2" in original[0]:
        # The control also checks revision equality in its join.
        original = [original[0].replace(" AND c.current<=2", ""), original[1]]
    prior = describe(original)[2]
    candidates = []
    for position, w in enumerate(case["winners"]):
        edits = w["edits"]
        if len(edits) != case["cost"] or not set(edits) <= EDITS:
            raise ValueError("invalid repair")
        target = programs[int(number(w["target"]))]["program"]
        tests, complexity, fields = describe(target)
        extra = sorted(fields - prior)
        work = [evaluate(tests, *probe)[1] for probe in WORKLOAD]
        risk = evaluate(tests, True, "pending", True)[0]
        score = [int(risk), len(extra), sum(work), complexity]
        candidates.append(dict(**w, position=position, score=score, addedFields=extra, work=work))
    ranked = sorted(candidates, key=lambda x: (x["score"], x["position"]))
    first = ranked[0]
    reason = "unchanged" if not case["cost"] else "only minimum"
    if len(ranked) > 1:
        reason = next((k for k, x, y in zip(CRITERIA, first["score"], ranked[1]["score"])
                       if x < y), "catalog order")
    return dict(cost=case["cost"], candidates=candidates, selected=first["position"],
                edits=first["edits"], target=first["target"], reason=reason,
                program=programs[first["target"]]["program"])


def encode_choice(choice):
    edits = ", ".join("." + e for e in choice["edits"])
    target = choice["program"]
    out = (".inl (" + ", ".join(map(literal, target)) + ")"
           if isinstance(target, list) else ".inr " + program(target))
    scores = ", ".join("[" + ", ".join(map(number, c["score"])) + "]" for c in choice["candidates"])
    return f"⟨[{edits}], {out}, [{scores}]⟩"


def generate(directory: Path, synthesis: Path):
    prior = read(synthesis / "validation.json")
    if ("UniversalRepairReplay" not in prior["kernelChecked"] or any(
            sha(synthesis / f) != prior["sha256"][f]
            for f in ("UniversalRepairReplay.lean", "research.json", "prior-use.json"))):
        raise ValueError("changed repair evidence")
    directory.mkdir(exist_ok=False)
    lines = ["import UniversalRepairReplay", "import Tests.RepairSelection",
             "set_option warningAsError true", "set_option maxRecDepth 8192",
             "set_option maxHeartbeats 64000000", "open ReviewSelection ClaimExamples",
             "namespace SelectionReplay"]
    proofs = ["Assurance.RepairSelection.best", "ReviewSelection.batch"]
    selections = {}
    for name, label, _, claim in PROFILES:
        data = read(synthesis / (name+".json"))
        if data["profile"] != name:
            raise ValueError("wrong profile")
        selections[name] = {}
        lines += ["namespace " + label, "open UniversalRepairReplay." + label]
        for kind in ("sql", "log", "control"):
            picks = [choose(c, data["programs"]) for c in data["cases"][kind]]
            selections[name][kind] = picks
            lines += [f"def {kind}Choices : List Choice := [\n  " +
                      ",\n  ".join(map(encode_choice, picks)) + "]",
                      f"theorem {kind}Selected : {kind}Sources.length = {kind}Choices.length ∧",
                      f"    ∀ x ∈ ({kind}Sources.zip {kind}Results).zip {kind}Choices, "
                      f"selected {claim} x.1.1 x.1.2 x.2 :=",
                      f"  ReviewSelection.batch {claim} {kind}Sources {kind}Results {kind}Choices "
                      f"{kind}Optimal (by decide +kernel) (by decide +kernel)"]
            proofs.append(label+"."+kind+"Selected")
        lines.append("end " + label)
    lines += ["run_cmd Lean.Elab.Command.liftTermElabM do",
              "  for thm in [" + ", ".join("``"+p for p in proofs) + "] do",
              "    Assurance.Language.auditAxioms thm", "end SelectionReplay", ""]
    path = directory / "SelectionReplay.lean"
    path.write_text("\n".join(lines), encoding="utf-8")
    manifest = dict(criteria=CRITERIA, workload=WORKLOAD, profiles=selections)
    (directory / "selection.json").write_text(json.dumps(manifest, indent=2)+"\n", encoding="utf-8")
    return path


def summarize(directory: Path, synthesis: Path):
    picks = read(directory / "selection.json")["profiles"]
    observations = read(directory / "observations.json")
    stats = {}
    lines = ["# Selected minimum repairs", "",
             "Each choice retains its minimum edit cost and universal correctness proof. "
             "A lower score wins at the first differing component. Scores give duplicate receipt risk, "
             "added guard dependencies, modeled guard work and structural complexity, in order. "
             "The final tie breaker is original synthesis order.", "",
             "The extra stress test permits a pending ticket alongside an existing receipt. "
             "A flag means all minimum choices for that source admit a duplicate in this hypothetical state. "
             "That state is unreachable in the current contract.", "",
             "[Choices and exact programs](selection.json) · [Store replay](observations.json) · "
             "[Lean proof](SelectionReplay.lean) · [Hashes](validation.json)"]
    for name, *_ in PROFILES:
        data = picks[name]
        measured = observations[name]
        if identify(data) != measured["evidence"]:
            raise ValueError("selection changed after runtime checks")
        summary = stats[name] = {}
        lines += ["", f"## {name}", "",
                  f"Replayed {measured['checkedHistories']} histories on {len(measured['targets'])} distinct "
                  f"selected targets. {len(measured['selectedWithRisk'])} targets carry the extra stress flag."]
        for kind, title in [("sql", "SQL"), ("log", "Event policies"), ("control", "Ceiling control")]:
            cases = data[kind]
            counts = Counter(p["reason"] for p in cases)
            tied = [p for p in cases if len(p["candidates"]) > 1]
            flags = [i for i, p in enumerate(cases) if p["target"] in measured["selectedWithRisk"]]
            summary[kind] = dict(sources=len(cases), tied=len(tied), unchanged=counts["unchanged"],
                                 reasons=counts, flagged=flags)
            lines += ["", f"### {title}", "",
                      "| Source | Cost | Options | Selected edits | Target | Score | Decided by | Flag |",
                      "| ---: | ---: | ---: | --- | ---: | --- | --- | --- |"]
            for i, p in enumerate(cases):
                chosen = p["candidates"][p["selected"]]
                if bool(chosen["score"][0]) != (i in flags) or (
                        i in flags and any(c["score"][0] == 0 for c in p["candidates"])):
                    raise ValueError("avoidable or incorrectly reported stress failure")
                edits = " + ".join(p["edits"]) or "unchanged"
                lines.append(f"| {i} | {p['cost']} | {len(p['candidates'])} | {edits} | {p['target']} | "
                             f"{chosen['score']} | {p['reason']} | {'yes' if i in flags else ''} |")
    (directory / "report.md").write_text("\n".join(lines)+"\n", encoding="utf-8")
    files = ["SelectionReplay.lean", "selection.json", "observations.json", "report.md"]
    validation = dict(kernelChecked=["AssuranceLean.RepairSelection", "Tests.RepairSelection",
                                     "UniversalRepairReplay", "SelectionReplay"], profiles=stats,
                      source=sha(synthesis / "UniversalRepairReplay.lean"),
                      sha256={f: sha(directory / f) for f in files})
    (directory / "validation.json").write_text(json.dumps(validation, indent=2)+"\n", encoding="utf-8")
    return stats
