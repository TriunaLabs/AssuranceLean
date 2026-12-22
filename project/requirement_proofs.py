"""Bind the search to every pair in the universal replay and check each verdict in Lean."""
from collections import Counter
import json
from pathlib import Path

from knowledge_proofs import boolean, read, sha
from store_proofs import number

DIRECTIONS = [("research", "prior-use", "ToResearch", "priorUse", "research"),
              ("prior-use", "research", "ToPrioruse", "research", "priorUse")]
ACTORS = {"alice": 0, "bob": 1}
CAUSES = {"delayed reopening": "delayedReopen", "stale commit": "stale",
          "second receipt": "overwrite", "refused fresh commit": "refusal"}


def operation(name):
    if name in ("withdraw", "republish"):
        return "." + name
    actor, action = name.split(".")
    if action not in ("read", "commit"):
        raise ValueError("unknown action")
    return f".{action} {ACTORS[actor]}"


def observation(raw):
    ok, phase, receipt = raw
    if phase not in ("pending", "approved", "reopened"):
        raise ValueError("unknown review phase")
    issued = "none"
    if receipt is not None:
        who, epoch = receipt
        issued = f"some ({ACTORS[who]}, {number(epoch)})"
    return f"({boolean(ok)}, .{phase}, {issued})"


def witness(f):
    ops = ", ".join(map(operation, f["path"]))
    expected = ", ".join(map(observation, f["required"]))
    observed = ", ".join(map(observation, f["actual"]))
    return f"⟨[{ops}], [{expected}], [{observed}], .{CAUSES[f['cause']]}⟩"


def generate(directory: Path, universal: Path, semantic: Path):
    info = read(universal / "validation.json")
    if ("UniversalReplay" not in info["kernelChecked"]
            or sha(universal / "UniversalReplay.lean") != info["sha256"]["UniversalReplay.lean"]
            or sha(semantic / "SemanticReplay.lean") != info["source"]
            or sha(semantic / "manifest.json") != read(semantic / "validation.json")["sha256"]["manifest.json"]):
        raise ValueError("changed transfer proof inputs")
    catalog = read(semantic / "manifest.json")["profiles"]
    data = read(directory / "search.json")
    lines = ["import UniversalReplay", "import Tests.RequirementCorrectness",
             "set_option warningAsError true", "set_option maxRecDepth 4096",
             "set_option maxHeartbeats 24000000", "open ReviewContract UniversalReview ClaimExamples",
             "namespace RequirementReplay"]
    proofs = ["Assurance.RequirementCorrectness.inductive_check", "ReviewContract.maintained",
              "ReviewContract.verified", "ReviewContract.refuted", "ReviewContract.controlCorrect"]
    for target, source, ns, a, b in DIRECTIONS:
        result, profile = data[target], catalog[target]
        if (result["target"] != target or result["source"] != source
                or len(result["policies"]) != len(profile["outputs"])
                or result["trials"] != [result["policies"][m["slot"]] for m in profile["matches"]]
                or {m["slot"] for m in profile["matches"]} != set(range(len(result["policies"])))):
            raise ValueError("inconsistent assignment")
        lines += ["namespace " + ns, f"def pairs := UniversalReplay.{ns}.pairs"]
        witnesses, verdicts = {}, []
        for f in result["trials"]:
            if f is None:
                verdicts.append("none")
            else:
                text = witness(f)
                if text not in witnesses:
                    name = f"w{len(witnesses)}"
                    witnesses[text] = name
                    lines.append(f"def {name} : Witness := {text}")
                verdicts.append("some " + witnesses[text])
        lines += ["def verdicts : List Verdict := [" + ", ".join(verdicts) + "]",
                  "theorem results : pairs.length = verdicts.length ∧",
                  f"    ∀ x ∈ pairs.zip verdicts, conclusion {a} {b} x.1 x.2 :=",
                  f"  classify {a} {b} pairs verdicts UniversalReplay.{ns}.equivalent",
                  "    (by decide +kernel) (by decide +kernel)",
                  "theorem localResults : pairs.length = verdicts.length ∧",
                  f"    ∀ x ∈ pairs.zip verdicts, conclusion {b} {b} x.1 x.2 :=",
                  f"  classify {b} {b} pairs verdicts",
                  f"    (allHistories {b} {b} pairs (by decide +kernel))",
                  "    (by decide +kernel) (by decide +kernel)",
                  f"def extra : Witness := {witness(result['capped'])}",
                  f"theorem ceiling : reproduced {a} (capped 2) extra = true := by decide +kernel",
                  f"theorem contrast : ¬ RowsOK {a} (capped 2) ∧ StreamOK {a} {b} control :=",
                  f"  ⟨refuted ceiling, controlCorrect {a} {b}⟩", "end " + ns]
        proofs += [ns+".results", ns+".localResults", ns+".contrast", "UniversalReplay."+ns+".binding"]
    lines += ["run_cmd Lean.Elab.Command.liftTermElabM do",
              "  for thm in [" + ", ".join("``"+p for p in proofs) + "] do",
              "    Assurance.Language.auditAxioms thm", "end RequirementReplay", ""]
    path = directory / "RequirementReplay.lean"
    path.write_text("\n".join(lines), encoding="utf-8")
    return path


def summarize(directory: Path, universal: Path):
    data = read(directory / "search.json")
    results = {}
    lines = ["# Universal requirement correctness", "",
             "Each row counts distinct implementations in its own domain. Linked SQL trials may share an event policy.",
             "", "| Profile | SQL proved | SQL refuted | Event policies proved | Event policies refuted |",
             "| --- | ---: | ---: | ---: | ---: |"]
    for target, source, *_ in DIRECTIONS:
        trials, policies = data[target]["trials"], data[source]["policies"]
        sql, log = trials.count(None), policies.count(None)
        if (len(trials), sql, len(policies), log) != (113, 19, 34, 4):
            raise ValueError("requirement coverage changed")
        results[source] = dict(sqlProved=sql, sqlRefuted=len(trials)-sql,
                               streamProved=log, streamRefuted=len(policies)-log,
                               sqlFailures=Counter(f["cause"] for f in trials if f),
                               streamFailures=Counter(f["cause"] for f in policies if f))
        lines.append(f"| {source} | {sql} | {len(trials)-sql} | {log} | {len(policies)-log} |")
    lines += ["", "## SQL findings by trial", "",
              "Trial numbers are zero-based within the source profile. Each listed failure has a checked trace.",
              "", "| SQL profile | Finding | Trials |", "| --- | --- | --- |"]
    for target, source, *_ in DIRECTIONS:
        for reason in ["proved", *CAUSES]:
            ids = [str(i) for i, f in enumerate(data[target]["trials"])
                   if (f["cause"] if f else "proved") == reason]
            lines.append(f"| {source} | {reason} | {', '.join(ids)} |")
    lines += ["", "The extra ceiling guard fails on call five in both domains. The uncapped event control "
              "meets the contract. These controls are outside the catalog counts.",
              "", "Universal results cover finite serialized histories under the modeled evidence and token semantics.",
              "Search misses require a proof. A failed proof or incomplete catalog stops validation.",
              "", "[Executed witnesses](search.json) · [Lean proofs](RequirementReplay.lean) · [Hashes](validation.json)", ""]
    (directory / "report.md").write_text("\n".join(lines), encoding="utf-8")
    validation = dict(kernelChecked=["AssuranceLean.RequirementCorrectness", "Tests.RequirementCorrectness",
                                     "UniversalReplay", "RequirementReplay"], profiles=results,
                      source=sha(universal / "UniversalReplay.lean"),
                      sha256={f: sha(directory / f) for f in ("RequirementReplay.lean", "search.json", "report.md")})
    (directory / "validation.json").write_text(json.dumps(validation, indent=2) + "\n", encoding="utf-8")
    return results
