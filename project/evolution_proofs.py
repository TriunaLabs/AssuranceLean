"""Connect old certificates, actual store failures and minimum v2 corrections in Lean."""
from collections import Counter
import json
from pathlib import Path

from knowledge_proofs import boolean, read, sha
from requirement_proofs import ACTORS, observation
from selection_proofs import choose, encode_choice
from semantic_proofs import program
from store_proofs import number
from universal_proofs import query
from universal_repair_proofs import PROFILES, result

FAMILIES = ("sql", "log", "control")


def encode_failure(failure):
    if failure is None:
        return "none"
    ops = []
    for name in failure["path"]:
        if name == "reconsider":
            ops.append(".reconsider 0")
        else:
            actor, action = name.split(".")
            if action not in ("read", "commit"):
                raise ValueError("unrecognized reviewer call")
            credential = " true" if action == "commit" else ""
            ops.append(f".ordinary (.{action} {ACTORS[actor]}{credential})")
    required = ", ".join(map(observation, failure["required"]))
    actual = ", ".join(map(observation, failure["actual"]))
    return f"some ⟨[{', '.join(ops)}], [{required}], [{actual}]⟩"


def generate(directory: Path, selection: Path):
    v = read(selection / "validation.json")
    if "SelectionReplay" not in v["kernelChecked"] or any(
            sha(selection / k) != v["sha256"][k] for k in ("selection.json", "SelectionReplay.lean")):
        raise ValueError("selection evidence changed")
    lines = ["import SelectionReplay", "import Tests.RequirementEvolution",
             "set_option warningAsError true", "set_option maxRecDepth 8192",
             "set_option maxHeartbeats 64000000", "open ClaimExamples EvolvedReview RepairReview",
             "namespace EvolutionReplay"]
    proofs = ["Assurance.RequirementEvolution.revalidate", "EvolvedReview.sqlProof",
              "EvolvedReview.logProof", "EvolvedReview.sound", "EvolvedReview.retains"]
    proposals = {}
    for name, label, _, claim in PROFILES:
        data = read(directory / (name+".json"))
        if data["profile"] != name:
            raise ValueError("wrong domain")
        lines += ["namespace "+label, "open UniversalRepairReplay."+label, "open SelectionReplay."+label,
                  "def historical := (sqlResults ++ logResults ++ controlResults).flatMap (·.targets)",
                  "def selected := (sqlChoices ++ logChoices ++ controlChoices).map (·.target)",
                  "def ids : List Nat := [" + ", ".join(map(number, data["allTargets"])) + "]",
                  "def chosen : List Nat := [" + ", ".join(map(number, data["selectedTargets"])) + "]"]
        entries = []
        proposals[name] = {}
        for case in data["cases"]:
            idx, src = case["priorId"], case["source"]
            old = data["programs"][case["original"]]
            if old["program"] != src or bool(old["failure"]) != bool(case["cost"]):
                raise ValueError("missing original observation")
            code = ".sql " + query(src) if isinstance(src, list) else ".log " + program(src)
            pick = choose(case, data["programs"])
            proposals[name][str(idx)] = pick
            entries.append(f"⟨{number(idx)}, {code}, {boolean(idx in data['selectedTargets'])}, "
                           f"{encode_failure(old['failure'])}, {result(case, data['programs'])}, "
                           f"{encode_choice(pick)}⟩")
        lines += ["def assessments : List Assessment := [\n  " + ",\n  ".join(entries) + "]",
                  "theorem evolved : coverage assessments historical selected ids chosen = true ∧",
                  f"    ∀ v ∈ assessments, justified {claim} v :=",
                  f"  EvolvedReview.batch {claim} assessments historical selected ids chosen",
                  "    (by decide +kernel) (by decide +kernel)", "end " + label]
        proofs.append(label+".evolved")
        proofs.extend(f"SelectionReplay.{label}.{kind}Selected" for kind in FAMILIES)
    lines += ["run_cmd Lean.Elab.Command.liftTermElabM do",
              "  for thm in [" + ", ".join("``"+p for p in proofs) + "] do",
              "    Assurance.Language.auditAxioms thm", "end EvolutionReplay", ""]
    (directory / "migration.json").write_text(json.dumps(proposals, indent=2)+"\n", encoding="utf-8")
    path = directory / "EvolutionReplay.lean"
    path.write_text("\n".join(lines), encoding="utf-8")
    return path


def summarize(directory: Path, selection: Path):
    previous = read(selection / "selection.json")["profiles"]
    picks = read(directory / "migration.json")
    results = {}
    lines = ["# Requirement evolution", "",
             "A supported approval can return to pending with a new revision and the original receipt. "
             "A second commit must fail. Old proofs retain their original scope.", "",
             "| Domain | Previously proved | Still valid | Fail | Selected before | Selected failures |",
             "| --- | ---: | ---: | ---: | ---: | ---: |"]
    details = []
    for name, *_ in PROFILES:
        data = read(directory / (name+".json"))
        choices = previous[name]
        cases = data["cases"]
        failed = {c["priorId"] for c in cases if c["cost"]}
        selected = set(data["selectedTargets"])
        flags = {c["target"] for kind in FAMILIES for p in choices[kind] for c in p["candidates"]
                 if c["score"][0]}
        changes = Counter("SQL" if isinstance(c["source"], list) else "event"
                          for c in cases if c["cost"])
        affected = {k: [i for i, c in enumerate(choices[k]) if c["target"] in failed] for k in FAMILIES}
        counts = Counter(c["cost"] for c in cases)
        if (len(cases), counts, changes, len(selected), len(failed & selected)) != (
                64, {0: 44, 1: 20}, {"SQL": 16, "event": 4}, 49, 15):
            raise ValueError("unexpected evolution results")
        results[name] = dict(unchanged=counts[0], failed=sorted(failed),
                             failedSelections=sorted(failed & selected), affectedSources=affected,
                             minimumRepairs=sum(len(c["winners"]) for c in cases if c["cost"]),
                             missingWarnings=sorted(failed-flags), falseAlarms=sorted(flags-failed))
        lines.append(f"| {name} | {len(cases)} | {counts[0]} | {len(failed)} | {len(selected)} | "
                     f"{len(failed & selected)} |")
        details += ["", f"## {name}", "",
                    f"The earlier stress check missed {len(failed-flags)} failures and raised "
                    f"{len(flags-failed)} false alarms. The search ran independently of those flags.", "",
                    "### Affected source IDs in the selection catalog", ""]
        for k, ids in affected.items():
            details.append(f"- {k} — " + (", ".join(map(str, ids)) or "none"))
        details += ["", "### Previously verified target IDs", "",
                    "| ID | Family | Selected before | Verdict | Minimum options | Recommended |",
                    "| ---: | --- | --- | --- | --- | --- |"]
        for c in cases:
            idx = c["priorId"]
            family = "SQL" if isinstance(c["source"], list) else "Event"
            options = [" + ".join(w["edits"]) or "unchanged" for w in c["winners"]]
            pick = " + ".join(picks[name][str(idx)]["edits"]) or "unchanged"
            details.append(f"| {idx} | {family} | {'yes' if idx in selected else 'no'} | "
                           f"{'fails' if c['cost'] else 'valid'} | {' or '.join(options)} | {pick} |")
    lines += ["", "IDs are local to the original catalogs. Multiple source decisions share one target. "
              "The selected program and the tied repairs are checked for every modeled finite history.",
              "", "[Migration choices](migration.json) · [Research](research.json) · "
              "[Prior commercial use](prior-use.json) · [Lean proof](EvolutionReplay.lean) · "
              "[Hashes](validation.json)", *details, ""]
    (directory / "report.md").write_text("\n".join(lines)+"\n", encoding="utf-8")
    files = ["research.json", "prior-use.json", "EvolutionReplay.lean", "migration.json", "report.md"]
    validation = dict(kernelChecked=["AssuranceLean.RequirementEvolution", "Tests.RequirementEvolution",
                                     "SelectionReplay", "EvolutionReplay"], profiles=results,
                      source=sha(selection / "SelectionReplay.lean"), sha256={f: sha(directory / f) for f in files})
    (directory / "validation.json").write_text(json.dumps(validation, indent=2)+"\n", encoding="utf-8")
    return results
