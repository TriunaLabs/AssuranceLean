"""Synthesize refund gates under the signed receipt obligations and optional replay laws."""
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
from refund_synthesis import (conditional_candidates, decision_term, enumerate_candidates, guard_term,
                              materialize, request_term, retry_check)
from verify_receipt import signed_payload, verify

sys.path.insert(0, str(PROJECT))
from requirement_impact import fingerprint, impact

SOURCE = PROJECT / "AssuranceRuntime/Refunds.lean"
REQUIREMENT = "LanguageWalkthrough.RefundLimitV1"
LINK = "LanguageWalkthrough.refundLimitFromHistory"
DECIDE = "AssuranceRuntime.Refunds.decideRefund"
LAWS = PROJECT / "Tests/RefundRetryLaw.lean"
REPLAY = ["AssuranceRuntime.Refunds." + n for n in ("acknowledges_booked_retry", "replay_requires_booking")]
PERSISTENCE = "AssuranceRuntime.Refunds.acknowledges_later_retry"
DETERMINACY = "AssuranceRuntime.Refunds.determined_from_empty"


def probes(bound, depth=2):
    # Try every history by increasing length. The Lean implementation computes the ledger.
    requests = [dict(id=i, units=u) for i in ("A", "B") for u in range(bound + 1)]
    for length in range(1, depth + 1):
        for cap in range(bound + 1):
            for seq in product(requests, repeat=length):
                yield dict(captured=cap, ledger=[], history=list(seq[:-1]), request=seq[-1])


def supplied_ledgers(bound):
    # Explore the Lean input type separately. A zero-unit row cannot be booked from empty.
    for cap in range(bound + 1):
        for i, n, j, m in product("AB", range(cap + 1), "AB", range(bound + 1)):
            yield dict(captured=cap, ledger=[dict(id=i, units=n)], history=[], request=dict(id=j, units=m))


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


def build(folder, src, prefix, inputs, *, conditional=False, baseline=False, persistent=False):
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
    modules = ["Refunds", "RefundRequirement"]
    driver = PROJECT / "Tests/RefundBehavior.lean"
    replay_laws = REPLAY + ([PERSISTENCE] if persistent else [])
    if conditional:
        # The baseline's extra proofs live outside the signed gate. Generated
        # modules carry their own proofs under the same declaration names.
        code = driver.read_text(encoding="utf-8")
        if baseline:
            shutil.copy2(LAWS, runtime)
            modules.append("RefundRetryLaw")
            code = "import AssuranceRuntime.RefundRetryLaw\n" + code
        driver = folder / "Probe.lean"
        code += f"""
#assurance_dependencies [{', '.join(replay_laws)}]
  within [AssuranceRuntime.Refunds, AssuranceRuntime.LLMContracts.Spending]
"""
        if persistent and baseline:
            code += f"#assurance_dependencies [{DETERMINACY}] within [AssuranceRuntime.Refunds]\n"
        driver.write_text(code, encoding="utf-8")
    for name in modules:
        run([lean, "-R", folder, "-o", runtime / f"{name}.olean", runtime / f"{name}.lean"], env)
        run([checker, "AssuranceRuntime." + name], env)
    raw = run([lean, "--run", driver], env, encode(inputs).decode() + "\n")
    graph_text, *additional, results_text = raw.splitlines()
    graph = fingerprint(json.loads(graph_text))
    if conditional:
        for name, node in fingerprint(json.loads(additional.pop(0))).items():
            graph.setdefault(name, node)
    results = json.loads(results_text)
    require(len(results["outcomes"]) == len(inputs), "incomplete probe results")
    proofs = []
    for name in [*NAMES, LINK] + (replay_laws if conditional else []):
        node = graph[name]
        require(node["kind"] == "theorem" and set(node["axioms"]) <= AXIOMS, f"invalid proof: {name}")
        proofs.append(dict(name=name, statementSha256=node["typeSha256"], axioms=node["axioms"]))
    snapshot = dict(sourceSha256=digest(src.encode()), graph=graph, requirement=results["requirement"],
                    decisionConstructors=results["decisions"],
                    kernelChecked=["AssuranceRuntime." + m for m in modules],
                    theorems=proofs[:len(NAMES)], requirementProof=proofs[len(NAMES)])
    if conditional:
        snapshot["replayLaws"] = proofs[len(NAMES) + 1:]
    if persistent and baseline:
        proof, = additional
        node = fingerprint(json.loads(proof))[DETERMINACY]
        require(node["kind"] == "theorem" and set(node["axioms"]) <= AXIOMS, "invalid determinacy proof")
        snapshot["determinacy"] = dict(name=DETERMINACY, statementSha256=node["typeSha256"], axioms=node["axioms"])
    return snapshot, results["outcomes"], env, lean, results["features"]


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
    roots = [*NAMES, REQUIREMENT, LINK, DECIDE]
    if "replayLaws" in baseline:
        roots.extend(t["name"] for t in baseline["replayLaws"])
        for before, after in zip(baseline["replayLaws"], variant["replayLaws"], strict=True):
            require(before["name"] == after["name"] and before["statementSha256"] == after["statementSha256"],
                    "changed replay obligation")
    diff = impact(baseline["graph"], variant["graph"], roots)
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


def analyze(candidate, history, bound, conditional=False, persistent=False):
    pin, platform = toolchain(PROJECT)
    prefix = Path(output(["lake", "env", "lean", "--print-prefix"], PROJECT))
    source = SOURCE.read_text(encoding="utf-8")
    conditional = conditional or persistent
    depth = 3 if conditional else 2
    generated = list(probes(bound, depth))
    reachable = len(generated)
    if persistent:
        generated.extend(supplied_ledgers(bound))
    inputs = generated + [dict(p["input"]["envelope"], history=[]) for _, p in history]
    with TemporaryDirectory() as tmp:
        baseline, left, env, lean, features = build(Path(tmp) / "baseline", source, prefix, inputs,
                                                   conditional=conditional, baseline=True, persistent=persistent)
        if not conditional:
            run([lean, LAWS], env)
        report = dict(schema="assurance.refund-impact/1", toolchain=pin, platform=platform,
                      historyStatus="replayed" if history else "notRequested", baseline=baseline)

        def evaluate(name, src, mapping=None):
            variant, right, alt_env, _, _ = build(Path(tmp) / name, src, prefix, inputs,
                                                 conditional=conditional, persistent=persistent)
            diff = check_targets(baseline, variant)
            search = compare(generated, left, right, lean, env, alt_env)
            if persistent:
                require(left[:reachable] == right[:reachable], "contradiction with determinacy theorem")
                search["fromEmpty"] = dict(probes=reachable, differences=0, theorem=DETERMINACY)
                search["suppliedLedger"] = dict(probes=len(generated) - reachable, differences=search["differences"])
            if mapping is not None:
                run([lean, "--stdin"], alt_env, retry_check(mapping))
                search["provedBookedRetryOutcome"] = mapping["replay"]
            decisions = historical_decisions(history, left[len(generated):], right[len(generated):], baseline, pin)
            return dict(candidate=variant, impact=diff, decisions=decisions,
                        adequacy=dict(**search, bound=bound, maxRequests=depth, ids=["A", "B"],
                                      baselineRetryProof="acknowledges_booked_retry"))

        if candidate:
            return report | evaluate("candidate", candidate.read_text(encoding="utf-8"))

        labels = baseline["decisionConstructors"]
        if conditional:
            count = len(generated)
            specs, rejected, duplicates = conditional_candidates(labels, generated, left[:count], features[:count],
                                                                  persistent=persistent)
            synthesis = dict(space="guarded single decision substitutions", rejected=rejected,
                             equivalentOnProbes=duplicates, enumerated=len(specs) + len(rejected) + len(duplicates))
            if persistent:
                found, failures, same = conditional_candidates(labels, generated[:reachable], left[:reachable],
                                                               features[:reachable], persistent=True)
                require(not found, "unexpected reachable candidate under the six laws")
                synthesis["fromEmpty"] = dict(probes=reachable, rejected=failures, equivalentOnProbes=same,
                                              alternatives=[], theorem=DETERMINACY)
        else:
            maps, rejected, checks = enumerate_candidates(labels, generated, left[:len(generated)])
            run([lean, "--stdin"], env, checks)
            specs = [dict(mapping=m) for m in maps if any(k != v for k, v in m.items())]
            synthesis = dict(space="total decision remappings", enumerated=len(maps) + len(rejected),
                             identityExcluded=1, rejected=rejected)
        alternatives = []
        for spec in specs:
            mapping = spec["mapping"]
            name = spec.get("name", f"alternative-{len(alternatives) + 1}")
            src = materialize(source, mapping, spec.get("guard"), LAWS.read_text(encoding="utf-8"),
                              persistent=persistent)
            print(f"Checking {name} of {len(specs)}", flush=True)
            result = evaluate(name, src, None if conditional else mapping)
            if conditional:
                expected = [dict(input=generated[i], baseline=left[i],
                                 candidate=dict(left[i], decision=mapping[left[i]["decision"]]))
                            for i in spec["changes"]]
                require(result["adequacy"]["disagreements"] == expected, "conditional gate differs from prediction")
                result["guard"] = spec["guard"]
            alternatives.append(dict(name=name, mapping=mapping, source=src, **result))
        require(alternatives, "no non-identity implementations survived the proof checks")
        # Keep the existing pairwise report for the closest behaviorally distinct gate.
        selected = min(alternatives, key=lambda a: a["adequacy"]["differences"] or float("inf"))
        report.update({k: selected[k] for k in ("candidate", "impact", "decisions", "adequacy")})
        report["synthesis"] = dict(**synthesis, selected=selected["name"],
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
    laws = parser.add_mutually_exclusive_group()
    laws.add_argument("--conditional", action="store_true", help="search guarded changes under five laws")
    laws.add_argument("--persistent", action="store_true", help="check six laws on histories and supplied ledgers")
    parser.add_argument("--bound", type=int, choices=range(1, 11), help="amount limit (default 3 conditional, 2 uniform)")
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    guarded = args.conditional or args.persistent
    if guarded and args.candidate:
        parser.error("guarded searches generate their own candidates")
    if guarded and args.bound == 1:
        parser.error("use --bound 2 or greater to reach two distinct bookings")
    if args.output.exists():
        parser.error("choose a new report path")
    if args.emit_dir and (args.emit_dir.exists() or args.emit_dir.resolve() == args.output.resolve()):
        parser.error("choose a new, separate directory for generated modules")
    try:
        output(["lake", "build", "+AssuranceLean.Dependencies", "+AssuranceRuntime.RefundRequirement",
                "refund_gate"], PROJECT)
        history = load_history(args.receipts, args.roots)
        report = analyze(args.candidate, history, args.bound or (3 if guarded else 2), guarded, args.persistent)
        if "synthesis" in report:
            search = report["synthesis"]
            if args.emit_dir:
                emit_sources(args.emit_dir, search["alternatives"])
            if args.persistent:
                print("Lean proved agreement for every finite history starting empty.")
                print("The following differences use externally supplied ledgers.")
            print(f"{search['enumerated']} proposals, {len(search['rejected'])} rejected, "
                  f"{len(search['alternatives'])} checked alternatives")
            for alt in search["alternatives"]:
                changes = ", ".join(f"{k} -> {v}" for k, v in alt["mapping"].items() if k != v)
                if "guard" in alt:
                    changes += " when " + guard_term(alt["guard"])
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
