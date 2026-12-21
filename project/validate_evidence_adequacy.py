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
                     text="An independent rerun reproduced a count of 12 in the patient cohort."),
    "prior-use": dict(title="Prior commercial use", claim="priorUse", rule="counsel-packet-review@1",
                      text="A commercial transaction for operation 8 produced the observed feature effect on build 42."),
}

HEADER = """import ObligationReplay
import Tests.EvidenceAdequacy

set_option warningAsError true
set_option maxHeartbeats 2000000
open Assurance.EvidenceAdequacy Assurance.EvidenceCandidates Assurance.Revalidation ObligationReplay ClaimExamples
namespace EvidenceReplay
"""


def decision(history, rule):
    match, = [(i, r) for i, r in enumerate(history["receipts"]) if r["review"]["proposal"]["rule"] == rule]
    index, receipt = match
    q = receipt["review"]["witness"]
    if q["atTime"] != 16 or not q["approved"] or q["pending"]:
        raise ValueError("expected the historical tick-16 approval")
    return index, receipt["packet"]


def atom_term(atom):
    """Encode the generator's syntax without inserting names from the evidence into Lean."""
    (kind, args), = atom.items()
    fields = {"present": ("slot",), "valueIs": ("slot", "expected"), "sameEvent": ("first", "second")}[kind]
    if set(args) != set(fields) or any(type(n) is not int or n < 0 for n in args.values()):
        raise ValueError("invalid candidate")
    return "(Atom." + kind + " " + " ".join(str(args[f]) for f in fields) + ")"


def terms(atoms):
    return "[" + ", ".join(map(atom_term, atoms)) + "]"


def proofs(name, result):
    """Replay the generated catalogue, unique benchmark minimum and each omission."""
    tag = name.replace("-", "_")
    claim = PROFILES[name]["claim"]
    checks, = result["repairs"]
    indices, = result["witnesses"]
    expected = [t["expected"] for t in result["terms"]]
    if not all(type(i) is int and i >= 0 for i in result["leaks"] + indices + expected):
        raise ValueError("missing or invalid counterexample")
    selected = terms(checks)
    ps = tag + "Rows"
    gate = tag + "Approved"
    lines = [
        f"def {ps} := rows {claim} {gate}",
        f"theorem {tag}_generated : pool {claim} = {terms(result['pool'])} := by decide +kernel",
        f"theorem {tag}_gap : (study {ps}).Gap := gap _ (by decide +kernel)",
        f"theorem {tag}_unsupported : (leaks {ps}).map (·.index) = {result['leaks']} := by decide +kernel",
        f"theorem {tag}_minima : repairs {ps} (pool {claim}) = [{selected}] := by decide +kernel",
        f"theorem {tag}_sufficient (cs : List Atom) (h : cs ∈ repairs {ps} (pool {claim}))",
        f"    (e : Evidence) (i : Nat) (approved : Bool) :",
        f"    guarded cs (probe {claim} approved e i) = (approved && (joined e == some {claim}.expected)) := by",
        f"  rw [{tag}_minima, List.mem_singleton] at h",
        "  subst cs",
        "  rcases e with ⟨_ | a, _ | b⟩ <;>",
        f"    simp [guarded, probe, {tag}_generated, Atom.holds, List.getD, joined, Option.any,",
        f"      show {claim}.expected = ({expected[0]}, {expected[1]}) from rfl] <;> grind",
    ]
    for n, (atom, index) in enumerate(zip(checks, indices, strict=True)):
        check = atom_term(atom)
        lines += [
            f"theorem {tag}_without_{n} :",
            f"    omission {ps} {selected} {check} = some {index} ∧",
            f"    isolates {ps} {selected} {check} {index} = true := by decide +kernel",
            f"theorem {tag}_needs_{n} :",
            f"    ¬ ∃ f : Bool × List Bool → Bool, ∀ p ∈ {ps}, f (view ((pool {claim}).erase {check}) p) = target p :=",
            f"  insufficient _ _ {index} (by decide +kernel)",
        ]
    return "\n".join(lines) + "\n"


def label(source, value):
    if source["measure"] == "cohort":
        return {1: "Patients", 2: "Pooled"}.get(value, f"Cohort {value}")
    return f"{source['measure'].capitalize()} {value}"


def describe(source, record):
    if not record:
        return "Absent"
    return f"{label(source, record['value'])}, {source['keySpace']} {record['key']}"


def explain(result, atom):
    (kind, args), = atom.items()
    schema = result["schema"]
    events = {t["measure"]: t["event"] for t in result["terms"]}
    if kind == "sameEvent":
        a, b = schema[args["first"]], schema[args["second"]]
        return (f"Match {a['keySpace']} IDs", f"{a['name']} and {b['name']} share `{events[a['measure']]}`")
    source = schema[args["slot"]]
    if kind == "present":
        return ("Require " + source["name"], f"Source of {source['measure']}")
    return (label(source, args["expected"]), f"{source['name']} measures {source['measure']} "
            f"for `{events[source['measure']]}`")


def render(results):
    lines = ["# Which claims could pass without support?", "",
             "The original signed decisions approved a review at tick 16. We tested a hypothetical policy "
             "that treats that approval as sufficient for a stronger claim. The additional records are synthetic "
             "alternatives, outside the signed history. Each row below shows what passes if just that check is omitted.", ""]
    for name, result in results.items():
        profile = PROFILES[name]
        left, right = result["schema"]
        total, unsupported = len(result["probes"]), len(result["leaks"])
        lines += [f"## {profile['title']}", "", f"**Claim under test** — {profile['text']}", "",
                  f"Review `{profile['rule']}` for `{result['subject']}`.", "",
                  f"Lean generated {len(result['pool'])} candidates and checked all {2 ** len(result['pool'])} subsets. "
                  f"The unique smallest repair blocks **{unsupported} unsupported cases out of {total}** "
                  f"and preserves {total - unsupported} supported cases.", "",
                  "| Candidate | Derived from | Selected |", "| --- | --- | --- |"]
        for atom in result["pool"]:
            title, why = explain(result, atom)
            selected = "Yes" if atom in result["repairs"][0] else "No"
            lines.append(f"| {title} | {why} | {selected} |")
        lines += ["", f"| Omitted check | {left['name']} | {right['name']} | Probe |",
                  "| --- | --- | --- | ---: |"]
        for check, i in zip(result["repairs"][0], result["witnesses"][0], strict=True):
            e = result["evidence"][i]
            lines.append(f"| {explain(result, check)[0]} | {describe(left, e['left'])} | "
                         f"{describe(right, e['right'])} | {i} |")
        lines += ["", f"Signed review packet `{result['packet']}`.", ""]
    lines += ["For each omitted check, a supported case looks identical to the unsupported case on every "
              "remaining candidate check. Lean proved that no rule using those remaining checks and the "
              "review result can separate the pair.", "",
              "Lean also proved the selected checks equivalent to the stated two-record support condition "
              "for arbitrary numeric keys and values, including missing records and denied reviews. "
              "Minimality is relative to the proposed checks. The counts describe constructed cases, "
              "not observed error rates. No scientific or legal conclusion follows from the model.", "",
              "The model assumes trustworthy source mappings, independent current records, one record per "
              "source and meaningful identifiers within this subject. These assumptions need separate evidence.", "",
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
        check("AssuranceLean.EvidenceCandidates")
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
        names = [line.split()[1] for block in declarations for line in block.splitlines()
                 if line.startswith("theorem ")]
        declarations += ["run_cmd", "  Lean.Elab.Command.liftTermElabM do",
                         "    for name in [" + ", ".join("``" + n for n in names) + "] do",
                         "      Assurance.Language.auditAxioms name"]
        replay.write_text("\n".join(declarations + ["end EvidenceReplay", ""]), encoding="utf-8")
        check("EvidenceReplay", output)
    validation = dict(toolchain=(PROJECT / "lean-toolchain").read_text().strip(), kernelChecked=checked,
                      axiomAudited=names, signedReplay="passed",
                      historySha256=hashlib.sha256((source / "report.json").read_bytes()).hexdigest(),
                      replaySha256=hashlib.sha256(replay.read_bytes()).hexdigest())
    for filename, data in [("report.json", results), ("validation.json", validation)]:
        (output / filename).write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    (output / "report.md").write_text(render(results), encoding="utf-8")
    print(output / "report.md")


if __name__ == "__main__":
    main()
