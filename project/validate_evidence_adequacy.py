"""Find missing claim checks on two signed review histories and kernel-replay the search."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from validate_adequacy import PROJECT, run


PROFILES = {
    "research": dict(title="Research", claim="research", rule="conditional-statement-review@1",
                     text="An independent rerun reproduced a count of 12 in the patient cohort.",
                     left="Cohort manifest", right="Independent count", key="run",
                     names={"leftValue": "Require the patient cohort", "rightValue": "Reproduce the reported count",
                            "sameKey": "Match the run IDs"}),
    "prior-use": dict(title="Prior commercial use", claim="priorUse", rule="counsel-packet-review@1",
                      text="A commercial transaction for operation 8 produced the observed feature effect on build 42.",
                      left="Commercial record", right="Independent effect record", key="transaction",
                      names={"leftValue": "Bind the transaction to operation 8", "rightValue": "Observe the effect on build 42",
                             "sameKey": "Match the transaction IDs"}),
}

HEADER = """import ObligationReplay
import Tests.EvidenceAdequacy

set_option warningAsError true
set_option maxHeartbeats 2000000
open Assurance.EvidenceAdequacy Assurance.Revalidation ObligationReplay ClaimExamples Check
namespace EvidenceReplay
"""


def decision(history, rule):
    match, = [(i, r) for i, r in enumerate(history["receipts"]) if r["review"]["proposal"]["rule"] == rule]
    index, receipt = match
    q = receipt["review"]["witness"]
    if q["atTime"] != 16 or not q["approved"] or q["pending"]:
        raise ValueError("expected the historical tick-16 approval")
    return index, receipt["packet"]


def proofs(name, result):
    """Emit only identifiers in this fixed Lean vocabulary and numeric witness indices."""
    tag = name.replace("-", "_")
    claim = PROFILES[name]["claim"]
    checks, = result["repairs"]
    indices, = result["witnesses"]
    if set(checks) != set(PROFILES[name]["names"]) or len(checks) != 3:
        raise ValueError("the regression minimum has changed")
    if not all(type(i) is int for i in result["leaks"] + indices):
        raise ValueError("missing or invalid counterexample")
    selected = "[" + ", ".join(checks) + "]"
    ps = tag + "Rows"
    gate = tag + "Approved"
    lines = [
        f"def {ps} := rows {claim} {gate}",
        f"theorem {tag}_gap : (study {ps}).Gap := gap _ (by decide +kernel)",
        f"theorem {tag}_unsupported : (leaks {ps}).map (·.index) = {result['leaks']} := by decide +kernel",
        f"theorem {tag}_minima : repairs {ps} pool = [{selected}] := by decide +kernel",
        f"theorem {tag}_sufficient (cs : List Check) (h : cs ∈ repairs {ps} pool)",
        f"    (e : Evidence) (i : Nat) (approved : Bool) :",
        f"    guarded cs (probe {claim} approved e i) = (approved && (joined e == some {claim}.expected)) := by",
        f"  rw [{tag}_minima, List.mem_singleton] at h",
        "  subst cs",
        "  exact exact_join _ _ _ _",
    ]
    for check, index in zip(checks, indices, strict=True):
        lines += [
            f"theorem {tag}_without_{check} :",
            f"    omission {ps} {selected} {check} = some {index} ∧",
            f"    isolates {ps} {selected} {check} {index} = true := by decide +kernel",
            f"theorem {tag}_needs_{check} :",
            f"    ¬ ∃ f : Bool × List Bool → Bool, ∀ p ∈ {ps}, f (view (pool.erase {check}) p) = target p :=",
            f"  insufficient _ _ {index} (by decide +kernel)",
        ]
    return "\n".join(lines) + "\n"


def describe(name, side, record):
    if not record:
        return "Absent"
    value = record["value"]
    if name == "research":
        label = {1: "Patients", 2: "Pooled"}[value] if side == "left" else f"Count {value}"
    else:
        label = ("Operation " if side == "left" else "Effect on build ") + str(value)
    return f"{label}, {PROFILES[name]['key']} {record['key']}"


def render(results):
    lines = ["# Which claims could pass without support?", "",
             "The original signed decisions approved a review at tick 16. We tested a hypothetical policy "
             "that treats that approval as sufficient for a stronger claim. The additional records are synthetic "
             "alternatives, outside the signed history. Each row below shows what passes if just that check is omitted.", ""]
    for name, result in results.items():
        profile = PROFILES[name]
        total, unsupported = len(result["probes"]), len(result["leaks"])
        lines += [f"## {profile['title']}", "", f"**Claim under test** — {profile['text']}", "",
                  f"Review `{profile['rule']}` for `{result['subject']}`.", "",
                  f"The review alone admits **{unsupported} unsupported cases out of {total}**. "
                  f"The unique smallest repair blocks all {unsupported} and preserves all {total - unsupported} "
                  f"supported cases. Lean checked all {2 ** len(result['pool'])} subsets.", "",
                  f"| Required check | {profile['left']} | {profile['right']} | Probe |",
                  "| --- | --- | --- | ---: |"]
        for check, i in zip(result["repairs"][0], result["witnesses"][0], strict=True):
            e = result["evidence"][i]
            lines.append(f"| {profile['names'][check]} | {describe(name, 'left', e['left'])} | "
                         f"{describe(name, 'right', e['right'])} | {i} |")
        lines += ["", f"Signed review packet `{result['packet']}`.", ""]
    lines += ["For each omitted check, a supported case looks identical to the unsupported case on every "
              "remaining candidate check. Lean proved that no rule using those remaining checks and the "
              "review result can separate the pair.", "",
              "Lean also proved the selected checks equivalent to the stated two-record support condition "
              "for arbitrary numeric keys and values, including missing records and denied reviews. "
              "Minimality is relative to the proposed checks. The counts describe constructed cases, "
              "not observed error rates. No scientific or legal conclusion follows from the model.", "",
              "[Lean proofs](EvidenceReplay.lean) · [All probes](report.json) · [Validation](validation.json)", ""]
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="fresh output directory")
    parser.add_argument("--source", type=Path, help="existing signed obligations replay to verify read-only")
    args = parser.parse_args()
    output = args.output.resolve()
    if output.exists():
        parser.error("choose a fresh directory")
    output.mkdir(parents=True)
    source = args.source.resolve() if args.source else output / "history"
    print("Building review gates and evidence adequacy", flush=True)
    run("lake", "build", "revalidate", "resolve_review", "minimum_evidence", "derive_obligations", "+AssuranceLean")
    demo = [sys.executable, "-X", "utf8", "-B", "runtime/demo_obligations.py", source]
    if not args.source:
        run(*demo)
    print(run(*demo, "--verify"), flush=True)
    histories = json.loads((source / "report.json").read_bytes())["profiles"]
    prefix = Path(run("lake", "env", "lean", "--print-prefix"))
    lean = prefix / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    checker = lean.with_name("leanchecker" + lean.suffix)
    checked = []
    with TemporaryDirectory() as folder:
        root = Path(folder)
        (root / "Tests").mkdir()
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([folder, str(PROJECT / ".lake/build/lib/lean")]))

        def check(module, directory=None):
            print("Checking", module, flush=True)
            if directory:
                path = Path(*module.split("."))
                run(lean, "-R", directory, "-o", root / path.with_suffix(".olean"),
                    directory / path.with_suffix(".lean"), env=env)
            run(checker, module, env=env)
            checked.append(module)

        check("AssuranceLean.EvidenceAdequacy")
        check("Tests.EvidenceAdequacy", PROJECT)
        check("ObligationReplay", source)
        declarations, queries, results = [HEADER], [], {}
        for name, profile in PROFILES.items():
            tag = name.replace("-", "_")
            i, packet = decision(histories[name], profile["rule"])
            declarations += [f"-- {profile['rule']} / {packet}",
                             f"def {tag}Approved := Resolution.close {tag}Review{i}",
                             f"theorem {tag}_review : {tag}Approved = true := {tag}_closed{i}", ""]
            queries.append(f"#eval IO.println (report {profile['claim']} {tag}Approved).compress")
            results[name] = dict(packet=packet, subject=histories[name]["subject"], rule=profile["rule"])
        search = output / "Discover.lean"
        search.write_text("\n".join(declarations + queries + ["end EvidenceReplay", ""]), encoding="utf-8")
        print("Searching both profiles", flush=True)
        found = run(lean, "-R", output, search, env=env).splitlines()
        for (name, result), line in zip(results.items(), found, strict=True):
            result.update(json.loads(line))
            print(name, len(result["leaks"]), "unsupported approvals", result["repairs"], flush=True)
            declarations.append(proofs(name, result))
        replay = output / "EvidenceReplay.lean"
        replay.write_text("\n".join(declarations + ["end EvidenceReplay", ""]), encoding="utf-8")
        check("EvidenceReplay", output)
    validation = dict(toolchain=(PROJECT / "lean-toolchain").read_text().strip(), kernelChecked=checked,
                      signedReplay="passed", historySha256=hashlib.sha256((source / "report.json").read_bytes()).hexdigest(),
                      replaySha256=hashlib.sha256(replay.read_bytes()).hexdigest())
    for filename, data in [("report.json", results), ("validation.json", validation)]:
        (output / filename).write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    (output / "report.md").write_text(render(results), encoding="utf-8")
    print(output / "report.md")


if __name__ == "__main__":
    main()
