"""Check host proposals against the prior catalogs and the universal contract."""
from collections import Counter
import json
from pathlib import Path

from knowledge_proofs import literal, read, sha
from semantic_proofs import program
from store_proofs import number

PROFILES = [("research", "Research", "Prioruse", "research"),
            ("prior-use", "Prioruse", "Research", "priorUse")]
EDITS = {"guardJoin", "guardFilter", "requireUnspent", "preserve", "pending", "unapproved",
         "atomic", "dropInitial", "replaceInitial", "dropCeiling", "moved", "spent", "approved",
         "dropLater", "replaceLater"}


def result(case, programs):
    plans, targets = [], []
    for win in case["winners"]:
        if not set(win["edits"]) <= EDITS or win not in case["tested"]:
            raise ValueError("unknown or untested edit")
        plans.append("[" + ", ".join("." + e for e in win["edits"]) + "]")
        target = programs[int(number(win["target"]))]["program"]
        if isinstance(target, list):
            targets.append(".inl (" + ", ".join(map(literal, target)) + ")")
        else:
            targets.append(".inr " + program(target))
    return f"⟨⟨{number(case['cost'])}, [{', '.join(plans)}]⟩, [{', '.join(targets)}]⟩"


def generate(directory: Path, requirements: Path):
    validation = read(requirements / "validation.json")
    if ("RequirementReplay" not in validation["kernelChecked"]
            or sha(requirements / "RequirementReplay.lean") != validation["sha256"]["RequirementReplay.lean"]):
        raise ValueError("missing checked requirements")
    lines = ["import RequirementReplay", "import Tests.UniversalRepair",
             "set_option warningAsError true", "set_option maxRecDepth 8192",
             "set_option maxHeartbeats 64000000", "open RepairReview ClaimExamples",
             "namespace UniversalRepairReplay"]
    proofs = ["Assurance.UniversalRepair.minimum", "RepairReview.proves", "RepairReview.disproves"]
    for name, label, other, claim in PROFILES:
        data = read(directory / (name+".json"))
        if data["profile"] != name:
            raise ValueError("unexpected profile")
        lines.append("namespace " + label)
        x, y = data["expectedPair"]
        lines.append(f"theorem opening : {claim}.expected = ({number(x)}, {number(y)}) := by decide +kernel")
        proofs.append(label+".opening")
        for kind, src in [
            ("sql", f"RequirementReplay.To{other}.pairs.map (fun t => .sql t.1)"),
            ("log", f"SemanticReplay.To{label}.outputs.map (fun d => .log d.policy)"),
            ("control", "[.sql (UniversalReview.capped 2)]")
        ]:
            cases = data["cases"][kind]
            encoded = [result(c, data["programs"]) for c in cases]
            lines += [f"def {kind}Sources : List Implementation := {src}",
                      f"def {kind}Results : List Result := [\n  " + ",\n  ".join(encoded) + "]",
                      f"theorem {kind}Optimal : {kind}Sources.length = {kind}Results.length ∧",
                      f"    ∀ x ∈ {kind}Sources.zip {kind}Results, optimal {claim} x.1 x.2 :=",
                      f"  batch {claim} {kind}Sources {kind}Results (by decide +kernel) (by decide +kernel)"]
            proofs.append(label+"."+kind+"Optimal")
        lines.append("end " + label)
        proofs += [f"RequirementReplay.To{other}.results", f"RequirementReplay.To{label}.localResults"]
    lines += ["run_cmd Lean.Elab.Command.liftTermElabM do",
              "  for thm in [" + ", ".join("``"+p for p in proofs) + "] do",
              "    Assurance.Language.auditAxioms thm", "end UniversalRepairReplay", ""]
    path = directory / "UniversalRepairReplay.lean"
    path.write_text("\n".join(lines), encoding="utf-8")
    return path


def summarize(directory: Path, requirements: Path):
    """Run only after elaboration and independent kernel replay."""
    stats = {}
    lines = ["# Minimum repairs for every modeled history", "",
             "Cost is the number of local edits. The kernel checks the full set of minimum scripts "
             "and the rendered target of each script. A zero cost means the original already meets the contract.",
             "", "| Domain | Family | Unchanged | Cost 1 | Cost 2 | Cost 3 | Minimum repairs |",
             "| --- | --- | ---: | ---: | ---: | ---: | ---: |"]
    details = []
    for name, *_ in PROFILES:
        data = read(directory / (name+".json"))
        stats[name] = {}
        for kind, label, size in [("sql", "SQL", 113), ("log", "Event policy", 34), ("control", "Ceiling", 1)]:
            cases = data["cases"][kind]
            counts = Counter(c["cost"] for c in cases)
            if len(cases) != size or max(counts) > 3:
                raise ValueError("unexpected catalog size or missing cost column")
            repairs = [w for c in cases if c["cost"] for w in c["winners"]]
            stats[name][kind] = dict(costs=[counts[i] for i in range(4)], repairs=len(repairs),
                                     tiedSources=sum(len(c["winners"]) > 1 for c in cases),
                                     scripts=sum(len(c["tested"]) for c in cases))
            lines.append(f"| {name} | {label} | {counts[0]} | {counts[1]} | {counts[2]} | "
                         f"{counts[3]} | {len(repairs)} |")
            details += ["", f"## {name} / {label}", "",
                        "| Local ID | Cost | All minimum edit sets and target IDs |", "| ---: | ---: | --- |"]
            for i, c in enumerate(cases):
                options = [" + ".join(w["edits"] or ["unchanged"]) + f" → {w['target']}" for w in c["winners"]]
                details.append(f"| {i} | {c['cost']} | {'<br>'.join(options)} |")
    lines += ["", "IDs start at zero. Target IDs index `programs` in the corresponding JSON file. "
              "Each candidate records observed replies, phases and receipts through its first failing probe "
              "or the full probe pool. The induction proof covers all finite serialized histories in the model.",
              "", "[Research](research.json) · [Prior commercial use](prior-use.json) · "
              "[Lean replay](UniversalRepairReplay.lean) · [Hashes](validation.json)", *details, ""]
    (directory / "report.md").write_text("\n".join(lines), encoding="utf-8")
    files = ["UniversalRepairReplay.lean", "research.json", "prior-use.json", "report.md"]
    validation = dict(kernelChecked=["AssuranceLean.UniversalRepair", "Tests.UniversalRepair",
                                     "RequirementReplay", "UniversalRepairReplay"], profiles=stats,
                      source=sha(requirements / "RequirementReplay.lean"),
                      sha256={f: sha(directory / f) for f in files})
    (directory / "validation.json").write_text(json.dumps(validation, indent=2)+"\n", encoding="utf-8")
    return stats
