"""Compare two Lean refund gates under the three receipt obligations."""
import argparse
from itertools import product
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

from records import digest, encode, read, require
from refund_metadata import AXIOMS, GATE, NAMES, PROJECT, output, toolchain
from verify_receipt import signed_payload, verify

sys.path.insert(0, str(PROJECT))
from requirement_impact import fingerprint, impact

SOURCE = PROJECT / "AssuranceRuntime/Refunds.lean"
REQUIREMENT = "LanguageWalkthrough.RefundLimitV1"
LINK = "LanguageWalkthrough.refundLimitFromHistory"
DECIDE = "AssuranceRuntime.Refunds.decideRefund"


def retry_variant(source):
    """Test mutation. Preserve the booking predicate while removing retry acknowledgement."""
    old = "else decideRequest captured ledger r.entry"
    lemma = "  · simpa [decideRefund, zero, Request.entry]"
    require(source.count(old) == source.count(lemma) == 1, "refund fixture changed; review the mutation")
    return source.replace(old, "else if decideRequest captured ledger r.entry = .book then .book else .refuse").replace(
        lemma, """  · have sameBooking (d : Decision) :
        (if d = .book then Decision.book else .refuse) = .book ↔ d = .book := by
      cases d <;> decide
    rw [decideRefund, ite_eq_right zero]
    apply (sameBooking (decideRequest captured ledger r.entry)).trans
    simpa [zero, Request.entry]""")


def probes(bound):
    # Try every history by increasing length. The Lean implementation computes the ledger.
    requests = [dict(id=i, units=u) for i in ("A", "B") for u in range(bound + 1)]
    for length in (1, 2):
        for cap in range(bound + 1):
            for seq in product(requests, repeat=length):
                yield dict(captured=cap, ledger=[], history=list(seq[:-1]), request=seq[-1])


def load_history(directory, roots_path):
    if directory is None:
        require(roots_path is None, "--roots requires --receipts")
        return []
    roots_path = roots_path or directory / "roots.json"
    files = sorted(p for p in directory.glob("*.json")
                   if p.name != "roots.json" and p.resolve() != roots_path.resolve())
    require(files, "empty receipt selection")
    roots = read(roots_path)
    history = []
    for path in files:
        packet = read(path)
        result = verify(packet, roots, GATE)
        require(result["verdict"] == "verified", f"{path.name}: {result}")
        p = signed_payload(packet, roots)
        history.append((path.name, p))
    return history


def run(command, env, stdin=None):
    result = subprocess.run(command, cwd=PROJECT, env=env, input=stdin, capture_output=True,
                            encoding="utf-8", timeout=300)
    if result.returncode:
        raise ValueError(f"{command[0]} failed: {(result.stdout + result.stderr)[-2400:]}")
    return result.stdout


def build(folder, src, prefix, inputs):
    # Keep both versions' logical module names and compile all downstream proof declarations afresh.
    runtime = folder / "AssuranceRuntime"
    runtime.mkdir(parents=True)
    lib = PROJECT / ".lake/build/lib/lean"
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [folder, lib])))
    lean = prefix / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    checker = lean.with_name("leanchecker" + lean.suffix)
    shutil.copy2(lib / "AssuranceRuntime/LLMContracts.olean", runtime)
    (runtime / "Refunds.lean").write_text(src, encoding="utf-8")
    shutil.copy2(PROJECT / "AssuranceRuntime/RefundRequirement.lean", runtime)
    for name in ("Refunds", "RefundRequirement"):
        run([lean, "-R", folder, "-o", runtime / f"{name}.olean", runtime / f"{name}.lean"], env)
        run([checker, "AssuranceRuntime." + name], env)
    raw = run([lean, "--run", "Tests/RefundBehavior.lean"], env, encode(inputs).decode() + "\n")
    graph_text, results_text = raw.splitlines()
    graph = fingerprint(json.loads(graph_text))
    results = json.loads(results_text)
    require(len(results["outcomes"]) == len(inputs), "incomplete probe results")
    proofs = []
    for name in [*NAMES, LINK]:
        node = graph[name]
        require(node["kind"] == "theorem" and set(node["axioms"]) <= AXIOMS, f"invalid proof: {name}")
        proofs.append(dict(name=name, statementSha256=node["typeSha256"], axioms=node["axioms"]))
    snapshot = dict(sourceSha256=digest(src.encode()), graph=graph, requirement=results["requirement"],
                    kernelChecked=["AssuranceRuntime.Refunds", "AssuranceRuntime.RefundRequirement"],
                    theorems=proofs[:-1], requirementProof=proofs[-1])
    return snapshot, results["outcomes"], env, lean


def certify(lean, env, probe, observation):
    # Only finite, internally generated requests are interpolated into the witness theorem.
    def request(r):
        return f'⟨"{r["id"]}", {r["units"]}⟩'

    cap = probe["captured"]
    decision = observation["decision"]
    prefix = ", ".join(map(request, probe["history"]))
    statement = (f"decideRefund {cap} ([{prefix}].foldl (post {cap}) []) "
                 f"{request(probe['request'])} = .{decision}")
    source = f"""import AssuranceRuntime.Refunds
set_option warningAsError true
open AssuranceRuntime.Refunds
theorem observed_decision : {statement} := by decide
#print axioms observed_decision
"""
    retry_violation = (len(probe["history"]) == 1 and probe["history"][0] == probe["request"]
                       and observation["before"] > 0 and decision != "replay")
    if retry_violation:
        source += f"""
theorem violates_retry : ¬ (∀ cap ledger req, decideRefund cap ledger req = .book →
    decideRefund cap (post cap ledger req) req = .replay) := by
  intro h
  have actual := h {cap} [] {request(probe["request"])} (by decide)
  rw [show decideRefund {cap} (post {cap} [] {request(probe["request"])}) {request(probe["request"])}
    = .{decision} by decide] at actual
  contradiction
#print axioms violates_retry
"""
    result = run([lean, "--stdin"], env, source)
    require(result.count("does not depend on any axioms") == 1 + int(retry_violation),
            "witness has unexpected axioms")
    return dict(statement=statement, retryLawRefuted=retry_violation)


def compare(generated, left, right, lean, env, alt_env):
    differences = [i for i in range(len(generated)) if left[i] != right[i]]
    witness = None
    if differences:
        i = differences[0]
        case = generated[i]
        witness = dict(input=case, baseline=left[i], candidate=right[i],
                       baselineTheorem=certify(lean, env, case, left[i]),
                       candidateTheorem=certify(lean, alt_env, case, right[i]))
    return dict(verdict="counterexample" if differences else "noWitnessWithinBound",
                probes=len(generated), differences=len(differences), witness=witness,
                disagreements=[dict(input=generated[i], baseline=left[i], candidate=right[i])
                               for i in differences])


def analyze(candidate, history, bound):
    pin, platform = toolchain(PROJECT)
    prefix = Path(output(["lake", "env", "lean", "--print-prefix"], PROJECT))
    source = SOURCE.read_text(encoding="utf-8")
    alternate = candidate.read_text(encoding="utf-8") if candidate else retry_variant(source)
    generated = list(probes(bound))
    inputs = generated + [dict(p["input"]["envelope"], history=[]) for _, p in history]
    with TemporaryDirectory() as tmp:
        baseline, left, env, lean = build(Path(tmp) / "baseline", source, prefix, inputs)
        variant, right, alt_env, _ = build(Path(tmp) / "candidate", alternate, prefix, inputs)
        require(baseline["theorems"] == variant["theorems"] and
                baseline["requirement"] == variant["requirement"] and
                baseline["requirementProof"] == variant["requirementProof"],
                "the proof targets, requirement revision or axioms differ")
        diff = impact(baseline["graph"], variant["graph"], [*NAMES, REQUIREMENT, LINK, DECIDE])
        # Keep the reference vocabulary fixed. New helpers may be introduced by the candidate.
        for name, kind in diff["changes"].items():
            require(name == DECIDE or kind in ("proof", "added"),
                    f"shared specification dependency changed: {name}")
        run([lean, "Tests/RefundRetryLaw.lean"], env)
        search = compare(generated, left, right, lean, env, alt_env)
        decisions = []
        for i, (name, p) in enumerate(history, len(generated)):
            require(p["requirement"] == baseline["requirement"] and p["theorems"] == baseline["theorems"]
                    and p["gate"]["toolchain"] == pin, f"{name}: receipt outside baseline scope")
            require(p["decision"] == left[i]["decision"] and p["writerView"]["after"] == left[i]["after"],
                    f"{name}: baseline replay differs")
            decisions.append(dict(receipt=name, capture=p["writerView"]["capture"], sequence=p["sequence"],
                                  request=p["input"]["envelope"]["request"], commit=p["gate"]["commit"],
                                  inputSha256=p["input"]["sha256"], gateSha256=p["gate"]["sha256"],
                                  original=left[i], projected=right[i], changed=left[i] != right[i]))
    return dict(schema="assurance.refund-impact/1", toolchain=pin, platform=platform,
                historyStatus="replayed" if history else "notRequested",
                baseline=baseline, candidate=variant, impact=diff, decisions=decisions,
                adequacy=dict(**search, bound=bound, maxRequests=2, ids=["A", "B"],
                              baselineRetryProof="acknowledges_booked_retry"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--candidate", type=Path, help="replacement Refunds.lean; default uses the retry mutation")
    parser.add_argument("--receipts", type=Path, help="also compare the signed receipts from a refund replay directory")
    parser.add_argument("--roots", type=Path, help="trusted public root for the supplied receipts")
    parser.add_argument("--bound", type=int, default=2, choices=range(1, 11))
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    if args.output.exists():
        parser.error("choose a new report path")
    try:
        output(["lake", "build", "+AssuranceLean.Dependencies", "+AssuranceRuntime.RefundRequirement",
                "refund_gate"], PROJECT)
        history = load_history(args.receipts, args.roots)
        report = analyze(args.candidate, history, args.bound)
        with args.output.open("x", encoding="utf-8", newline="\n") as f:
            json.dump(report, f, sort_keys=True, indent=2)
            f.write("\n")
        print(json.dumps({k: v for k, v in report["adequacy"].items() if k != "disagreements"}, indent=2))
        if history:
            print("Changed historical outcomes:", sum(d["changed"] for d in report["decisions"]),
                  "of", len(history))
    except (ValueError, KeyError, OSError, subprocess.SubprocessError) as exc:
        parser.exit(2, f"{exc}\n")


if __name__ == "__main__":
    main()
