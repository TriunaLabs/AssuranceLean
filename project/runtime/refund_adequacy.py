"""Synthesize and compare Lean refund gates under the three receipt obligations."""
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
from refund_synthesis import decision_term, enumerate_candidates, materialize, request_term, retry_check
from verify_receipt import signed_payload, verify

sys.path.insert(0, str(PROJECT))
from requirement_impact import fingerprint, impact

SOURCE = PROJECT / "AssuranceRuntime/Refunds.lean"
REQUIREMENT = "LanguageWalkthrough.RefundLimitV1"
LINK = "LanguageWalkthrough.refundLimitFromHistory"
DECIDE = "AssuranceRuntime.Refunds.decideRefund"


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
    (runtime / "Refunds.lean").write_bytes(src.encode())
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
                    decisionConstructors=results["decisions"],
                    kernelChecked=["AssuranceRuntime.Refunds", "AssuranceRuntime.RefundRequirement"],
                    theorems=proofs[:-1], requirementProof=proofs[-1])
    return snapshot, results["outcomes"], env, lean


def certify(lean, env, probe, observation):
    # Only finite, internally generated requests are interpolated into the witness theorem.
    cap = probe["captured"]
    decision = observation["decision"]
    statement = f"{decision_term(probe)} = .{decision}"
    source = f"""import AssuranceRuntime.Refunds
set_option warningAsError true
open AssuranceRuntime.Refunds
theorem observed_decision : {statement} := by decide
#print axioms observed_decision
"""
    retry_violation = (len(probe["history"]) == 1 and probe["history"][0] == probe["request"]
                       and observation["before"] > 0 and decision != "replay")
    if retry_violation:
        request = request_term(probe["request"])
        source += f"""
theorem violates_retry : ¬ (∀ cap ledger req, decideRefund cap ledger req = .book →
    decideRefund cap (post cap ledger req) req = .replay) := by
  intro h
  have actual := h {cap} [] {request} (by decide)
  rw [show decideRefund {cap} (post {cap} [] {request}) {request} = .{decision} by decide] at actual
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


def check_targets(baseline, variant):
    for field in ("decisionConstructors", "theorems", "requirement", "requirementProof"):
        require(baseline[field] == variant[field], f"candidate differs from baseline in {field}")
    diff = impact(baseline["graph"], variant["graph"], [*NAMES, REQUIREMENT, LINK, DECIDE])
    for name, kind in diff["changes"].items():
        require(name == DECIDE or kind in ("proof", "added"),
                f"shared specification dependency changed: {name}")
    return diff


def historical_decisions(history, left, right, baseline, pin):
    decisions = []
    for (name, p), original, projected in zip(history, left, right, strict=True):
        require(p["requirement"] == baseline["requirement"] and p["theorems"] == baseline["theorems"]
                and p["gate"]["toolchain"] == pin, f"{name}: receipt outside baseline scope")
        require(p["decision"] == original["decision"] and p["writerView"]["after"] == original["after"],
                f"{name}: baseline replay differs")
        decisions.append(dict(receipt=name, capture=p["writerView"]["capture"], sequence=p["sequence"],
                              request=p["input"]["envelope"]["request"], commit=p["gate"]["commit"],
                              inputSha256=p["input"]["sha256"], gateSha256=p["gate"]["sha256"],
                              original=original, projected=projected, changed=original != projected))
    return decisions


def analyze(candidate, history, bound):
    pin, platform = toolchain(PROJECT)
    prefix = Path(output(["lake", "env", "lean", "--print-prefix"], PROJECT))
    source = SOURCE.read_text(encoding="utf-8")
    generated = list(probes(bound))
    inputs = generated + [dict(p["input"]["envelope"], history=[]) for _, p in history]
    with TemporaryDirectory() as tmp:
        baseline, left, env, lean = build(Path(tmp) / "baseline", source, prefix, inputs)
        run([lean, "Tests/RefundRetryLaw.lean"], env)
        report = dict(schema="assurance.refund-impact/1", toolchain=pin, platform=platform,
                      historyStatus="replayed" if history else "notRequested", baseline=baseline)

        def evaluate(name, src, mapping=None):
            variant, right, alt_env, _ = build(Path(tmp) / name, src, prefix, inputs)
            diff = check_targets(baseline, variant)
            search = compare(generated, left, right, lean, env, alt_env)
            if mapping is not None:
                run([lean, "--stdin"], alt_env, retry_check(mapping))
                search["provedBookedRetryOutcome"] = mapping["replay"]
            decisions = historical_decisions(history, left[len(generated):], right[len(generated):], baseline, pin)
            return dict(candidate=variant, impact=diff, decisions=decisions,
                        adequacy=dict(**search, bound=bound, maxRequests=2, ids=["A", "B"],
                                      baselineRetryProof="acknowledges_booked_retry"))

        if candidate:
            return report | evaluate("candidate", candidate.read_text(encoding="utf-8"))

        labels = baseline["decisionConstructors"]
        maps, rejected, checks = enumerate_candidates(labels, generated, left[:len(generated)])
        run([lean, "--stdin"], env, checks)
        alternatives = []
        for mapping in maps:
            if all(k == v for k, v in mapping.items()):
                continue
            name = f"alternative-{len(alternatives) + 1}"
            src = materialize(source, mapping)
            result = evaluate(name, src, mapping)
            alternatives.append(dict(name=name, mapping=mapping, source=src, **result))
        require(alternatives, "no non-identity implementations survived the proof checks")
        # Keep the existing pairwise report for the closest behaviorally distinct gate.
        selected = min(alternatives, key=lambda a: a["adequacy"]["differences"] or float("inf"))
        report.update({k: selected[k] for k in ("candidate", "impact", "decisions", "adequacy")})
        report["synthesis"] = dict(space="total decision remappings", enumerated=len(maps) + len(rejected),
                                   identityExcluded=1, rejected=rejected, selected=selected["name"],
                                   selectionRule="fewest differing probes among distinct behaviors",
                                   alternatives=alternatives)
        return report


def emit_sources(directory, alternatives):
    with TemporaryDirectory(dir=directory.parent) as tmp:
        root = Path(tmp) / "modules"
        for alternative in alternatives:
            folder = root / alternative["name"]
            folder.mkdir(parents=True)
            (folder / "Refunds.lean").write_bytes(alternative["source"].encode())
        root.rename(directory)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--candidate", type=Path, help="compare a supplied Refunds.lean instead of synthesizing")
    mode.add_argument("--emit-dir", type=Path, help="new directory for the generated Lean implementations")
    parser.add_argument("--receipts", type=Path, help="also compare the signed receipts from a refund replay directory")
    parser.add_argument("--roots", type=Path, help="trusted public root for the supplied receipts")
    parser.add_argument("--bound", type=int, default=2, choices=range(1, 11))
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    if args.output.exists():
        parser.error("choose a new report path")
    if args.emit_dir and (args.emit_dir.exists() or args.emit_dir.resolve() == args.output.resolve()):
        parser.error("choose a new, separate directory for generated modules")
    try:
        output(["lake", "build", "+AssuranceLean.Dependencies", "+AssuranceRuntime.RefundRequirement",
                "refund_gate"], PROJECT)
        history = load_history(args.receipts, args.roots)
        report = analyze(args.candidate, history, args.bound)
        if "synthesis" in report:
            search = report["synthesis"]
            if args.emit_dir:
                emit_sources(args.emit_dir, search["alternatives"])
            print(f"{search['enumerated']} mappings, {len(search['rejected'])} rejected, "
                  f"{search['identityExcluded']} identity excluded")
            for alt in search["alternatives"]:
                changes = ", ".join(f"{k} -> {v}" for k, v in alt["mapping"].items() if k != v)
                count = alt["adequacy"]["differences"]
                historical = sum(d["changed"] for d in alt["decisions"])
                extra = f", {historical} changed receipt projections" if history else ""
                print(f"{alt['name']} ({changes}) {count} differing probes{extra}")
            print("Selected", search["selected"])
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
