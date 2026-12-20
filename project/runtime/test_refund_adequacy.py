"""End-to-end and graph regression controls for the local refund comparison."""
from copy import deepcopy
import json
import os
from pathlib import Path
import subprocess
import sys

from records import digest, encode, read, require
from refund_adequacy import (DECIDE, DETERMINACY, LINK, NAMES, PERSISTENCE, PROJECT, REPLAY, REQUIREMENT,
                             ZERO_RULE, check_targets, compare, run)
from refund_synthesis import decision_maps, request_term
from verify_receipt import input_envelope, row
from requirement_impact import impact


def check_graph(graph):
    # Editing a proof is distinct from changing a definition that appears through post.
    roots = [*NAMES, REQUIREMENT, LINK]
    require(not impact(graph, graph, roots)["affected"], "unchanged snapshot has impact")
    rewritten = deepcopy(graph)
    rewritten[NAMES[0]]["bodySha256"] = "0" * 64
    proof_only = impact(graph, rewritten, roots)
    require(proof_only["changes"] == {NAMES[0]: "proof"} and REQUIREMENT not in proof_only["affected"],
            "proof rewrite marked as a requirement edit")
    revised = deepcopy(graph)
    revised[REQUIREMENT]["bodySha256"] = "1" * 64
    require(set(impact(graph, revised, roots)["affected"]) == {REQUIREMENT, LINK},
            "requirement change did not follow the proof link")
    removed = deepcopy(graph)
    del removed[DECIDE]
    require(impact(graph, removed, [REQUIREMENT])["affected"][REQUIREMENT][0]["after"] is None,
            "lost historical dependency")


def check_synthesis(data, directory):
    baseline, search = data["baseline"], data["synthesis"]
    labels = baseline["decisionConstructors"]
    require(len(list(decision_maps(["y", "x"]))) == 4, "fixed synthesis alphabet")
    alternatives, rejected = search["alternatives"], search["rejected"]
    require((search["enumerated"], search["identityExcluded"], len(rejected), len(alternatives))
            == (27, 1, 23, 3), "incomplete decision search")
    mappings = {tuple(row["mapping"][k] for k in labels) for row in rejected + alternatives}
    require(len(mappings) == 26 and tuple(labels) not in mappings, "duplicate or identity mapping")
    for row in rejected:
        require(row["mapping"][row["baseline"]] == row["candidate"] and
                (row["baseline"] == "book") != (row["candidate"] == "book"),
                "invalid rejection witness")
    results = {}
    for alt in alternatives:
        mapping, variant, comparison = alt["mapping"], alt["candidate"], alt["adequacy"]
        require(mapping["book"] == "book" and comparison["provedBookedRetryOutcome"] == mapping["replay"],
                "incorrect generated gate")
        for field in ("kernelChecked", "theorems", "requirement", "requirementProof"):
            require(variant[field] == baseline[field], f"generated variant changed {field}")
        source = (directory / alt["name"] / "Refunds.lean").read_bytes()
        require(source == alt["source"].encode() and digest(source) == variant["sourceSha256"],
                "emitted source differs from checked module")
        witness = comparison["witness"]
        require(comparison["verdict"] == "counterexample" and comparison["probes"] == 126 and
                witness["baselineTheorem"]["statement"] != witness["candidateTheorem"]["statement"],
                "no checked disagreement")
        for case in comparison["disagreements"]:
            old, new = case["baseline"], case["candidate"]
            require(new == dict(old, decision=mapping[old["decision"]]), "unexpected ledger or decision")
        results[mapping["replay"], mapping["refuse"]] = (
            comparison["differences"], sum(d["changed"] for d in alt["decisions"]))
    require(results == {("refuse", "refuse"): (6, 2), ("replay", "replay"): (96, 6),
                        ("refuse", "replay"): (102, 8)}, "unexpected generated behaviors")
    closest = min(alternatives, key=lambda a: a["adequacy"]["differences"])
    require(search["selected"] == closest["name"] and data["candidate"] == closest["candidate"],
            "incorrect pairwise selection")


def check_conditional(data, directory):
    baseline, search = data["baseline"], data["synthesis"]
    require(len(baseline["theorems"]) == 3 and [t["name"] for t in baseline["replayLaws"]] == REPLAY,
            "missing replay or receipt obligations")
    require("AssuranceRuntime.RefundRetryLaw" in baseline["kernelChecked"], "missing baseline replay check")
    alts, rejected, duplicates = search["alternatives"], search["rejected"], search["equivalentOnProbes"]
    require((search["enumerated"], len(rejected), len(duplicates), len(alts)) == (114, 81, 28, 5),
            "incomplete conditional search")
    require({s["obligation"] for s in rejected} == {"refund_book_iff", "acknowledges_booked_retry",
                                                     "replay_requires_booking"}, "missing screening control")
    require(any(not row["guard"] and row["mapping"]["refuse"] == "replay" and
                row["obligation"] == "replay_requires_booking" for row in rejected),
            "fifth law did not reject unconditional false replays")
    require(all(row["guard"] for row in alts), "uniform change survived the replay laws")
    signatures = set()
    for alt in alts:
        gate, checks = alt["candidate"], alt["adequacy"]
        require(gate["theorems"] == baseline["theorems"] and gate["requirementProof"] == baseline["requirementProof"]
                and gate["requirement"] == baseline["requirement"], "changed receipt obligations")
        require([(t["name"], t["statementSha256"]) for t in gate["replayLaws"]] ==
                [(t["name"], t["statementSha256"]) for t in baseline["replayLaws"]], "changed replay law")
        require("AssuranceRuntime.Refunds" in gate["kernelChecked"], "unchecked conditional module")
        source = (directory / alt["name"] / "Refunds.lean").read_bytes()
        require(source == alt["source"].encode() and digest(source) == gate["sourceSha256"],
                "emitted conditional module differs from checked source")
        for root in [*NAMES, *REPLAY, REQUIREMENT, LINK]:
            require(any(c["declaration"] == DECIDE for c in alt["impact"]["affected"][root]),
                    f"lost conditional impact on {root}")
        require((checks["probes"], checks["maxRequests"], checks["verdict"]) == (2336, 3, "counterexample"),
                "missing three-request search")
        witness = checks["witness"]
        require(witness["baselineTheorem"]["statement"].endswith("= .replay") and
                witness["candidateTheorem"]["statement"].endswith("= .refuse"),
                "missing checked delayed-retry witness")
        signature = set()
        for case in checks["disagreements"]:
            p = case["input"]
            first, second = p["history"]
            total = first["units"] + second["units"]
            require(first == p["request"] and first["id"] != second["id"] and
                    min(first["units"], second["units"]) > 0 and total <= p["captured"] and
                    case["baseline"] == dict(before=total, after=total, decision="replay") and
                    case["candidate"] == dict(before=total, after=total, decision="refuse"),
                    "unexpected disagreement outside delayed retries")
            signature.add((p["captured"], first["id"], first["units"], second["units"]))
        signatures.add(frozenset(signature))
        require(len(alt["decisions"]) == 20 and not any(d["changed"] for d in alt["decisions"]),
                "unexpected historical change")
    require(sorted(map(len, signatures)) == [2, 2, 6, 6, 8], "duplicate or missing conditional behaviors")
    require(data["adequacy"]["differences"] == 2, "wrong conditional selection")
    tampered = deepcopy(data["candidate"])
    tampered["replayLaws"][1]["statementSha256"] = "0" * 64
    try:
        check_targets(baseline, tampered)
    except ValueError as exc:
        require(str(exc) == "changed replay obligation", "unexpected rejection reason")
    else:
        raise ValueError("weakened fifth obligation was accepted")


def refute_persistence(alt):
    """Check the earlier gate's actual post-state, including its intervening request."""
    probe = alt["adequacy"]["witness"]["input"]
    cap = probe["captured"]
    first, second = map(request_term, probe["history"])
    proof = f"""
open AssuranceRuntime.Refunds
theorem fails_later_retry : ¬ (∀ cap ledger req later, decideRefund cap ledger req = .book →
    decideRefund cap (List.foldl (post cap) (post cap ledger req) later) req = .replay) := by
  intro law
  have result := law {cap} [] {first} [{second}] (by decide)
  have actual : decideRefund {cap} (List.foldl (post {cap}) (post {cap} [] {first}) [{second}])
      {first} = .refuse := by decide
  rw [actual] at result
  contradiction
#print axioms fails_later_retry
"""
    output = run(["lake", "env", "lean", "--stdin"], os.environ, alt["source"] + proof)
    require("does not depend on any axioms" in output, "unchecked delayed-retry refutation")


def check_persistent(data, directory, previous):
    baseline, search = data["baseline"], data["synthesis"]
    require([t["name"] for t in baseline["replayLaws"]] == [*REPLAY, PERSISTENCE] and
            baseline["determinacy"]["name"] == DETERMINACY and
            "AssuranceRuntime.RefundRetryLaw" in baseline["kernelChecked"], "missing lifetime proofs")
    reachable = search["fromEmpty"]
    require((reachable["probes"], len(reachable["rejected"]), len(reachable["equivalentOnProbes"]),
             reachable["alternatives"], reachable["theorem"]) == (2336, 86, 28, [], DETERMINACY),
            "unexpected reachable behavior")
    failures = [f for f in reachable["rejected"] if f["obligation"] == PERSISTENCE.split(".")[-1]]
    old = previous["synthesis"]["alternatives"]
    require(len(failures) == len(old) == 5, "missing delayed-retry violations")
    for alt in old:
        require(any(f["mapping"] == alt["mapping"] and f["guard"] == alt["guard"] and
                    f["input"] == alt["adequacy"]["witness"]["input"] for f in failures),
                "sixth law missed a former witness")
        refute_persistence(alt)
    alts = search["alternatives"]
    require((search["enumerated"], len(search["rejected"]), len(search["equivalentOnProbes"]), len(alts))
            == (114, 90, 21, 3), "incomplete supplied-ledger search")
    require(sorted(a["adequacy"]["differences"] for a in alts) == [2, 6, 8], "unexpected difference counts")
    for alt in alts:
        gate, checks = alt["candidate"], alt["adequacy"]
        require(check_targets(baseline, gate) == alt["impact"] and
                "AssuranceRuntime.Refunds" in gate["kernelChecked"], "changed six-law target")
        require(any(c["declaration"] == DECIDE for c in alt["impact"]["affected"][PERSISTENCE]),
                "missing dependency on the gate")
        source = (directory / alt["name"] / "Refunds.lean").read_bytes()
        require(source == alt["source"].encode() and digest(source) == gate["sourceSha256"],
                "unverified emitted gate")
        require(checks["fromEmpty"] == dict(probes=2336, differences=0, theorem=DETERMINACY) and
                checks["suppliedLedger"] == dict(probes=160, differences=checks["differences"]),
                "confused historical and supplied states")
        witness = checks["witness"]
        require("Request.entry" in witness["candidateTheorem"]["statement"] and
                witness["baselineTheorem"]["statement"].endswith("= .refuse") and
                witness["candidateTheorem"]["statement"].endswith("= .replay"),
                "missing seeded-ledger certificate")
        for case in checks["disagreements"]:
            p = case["input"]
            require(not p["history"] and p["ledger"] == [p["request"]] and p["request"]["units"] == 0,
                    "unexpected boundary case")
            try:
                row(p["ledger"][0], committed=True)
            except ValueError as exc:
                require(str(exc) == "zero-unit committed row", "wrong invalid ledger classification")
            else:
                raise ValueError("receipt verifier accepted the boundary case")
        require(len(alt["decisions"]) == 20 and not any(d["changed"] for d in alt["decisions"]),
                "a historical outcome changed")


def refute_zero_rule(alt):
    probe = alt["adequacy"]["witness"]["input"]
    req = request_term(probe["request"])
    cap = probe["captured"]
    require(probe["ledger"] == [probe["request"]] and probe["request"]["units"] == 0,
            "missing original zero-unit witness")
    proof = f"""
open AssuranceRuntime.Refunds
theorem fails_zero_rule : ¬ (∀ cap ledger (req : Request), req.units = 0 →
    decideRefund cap ledger req = .refuse) := by
  intro law
  have result := law {cap} [Request.entry {req}] {req} rfl
  have actual : decideRefund {cap} [Request.entry {req}] {req} = .replay := by decide
  rw [actual] at result
  contradiction
#print axioms fails_zero_rule
"""
    output = run(["lake", "env", "lean", "--stdin"], os.environ, alt["source"] + proof)
    require("does not depend on any axioms" in output, "unchecked zero-unit refutation")


def check_seven(data, directory, previous):
    baseline, search = data["baseline"], data["synthesis"]
    require(data["lawCount"] == 7 and len(baseline["theorems"]) == 3 and
            [t["name"] for t in baseline["replayLaws"]] == [*REPLAY, PERSISTENCE, ZERO_RULE],
            "missing zero-unit law")
    require(baseline["determinacy"]["name"] == DETERMINACY and
            search["fromEmpty"]["alternatives"] == [], "lost agreement from empty")
    require((search["enumerated"], len(search["rejected"]), len(search["equivalentOnProbes"]),
             len(search["alternatives"])) == (306, 202, 102, 2), "unexpected seven-law search")
    for old in previous["synthesis"]["alternatives"]:
        require(any(f["guard"] == old["guard"] and f["mapping"] == old["mapping"] and
                    f["obligation"] == "refuses_zero_units" for f in search["rejected"]),
                "previous zero-unit alternative survived")
        refute_zero_rule(old)
    require(sorted(a["adequacy"]["differences"] for a in search["alternatives"]) == [8, 16],
            "missing conditional behaviors")
    for alt in search["alternatives"]:
        gate, checks = alt["candidate"], alt["adequacy"]
        require(check_targets(baseline, gate) == alt["impact"] and
                "AssuranceRuntime.Refunds" in gate["kernelChecked"] and
                any(c["declaration"] == DECIDE for c in alt["impact"]["affected"][ZERO_RULE]),
                "unchecked seventh proof or missing gate dependency")
        source = (directory / alt["name"] / "Refunds.lean").read_bytes()
        require(source == alt["source"].encode() and digest(source) == gate["sourceSha256"],
                "emitted source differs from checked source")
        require(checks["fromEmpty"] == dict(probes=2336, differences=0, theorem=DETERMINACY) and
                checks["suppliedLedger"]["oneRow"] == dict(probes=160, differences=0) and
                checks["suppliedLedger"]["twoRows"] == dict(probes=640, differences=checks["differences"]),
                "incorrect scope of disagreement")
        w = checks["witness"]
        require(all(r["units"] > 0 for r in w["input"]["ledger"]) and
                w["baselineTheorem"]["statement"].endswith("= .refuse") and
                w["candidateTheorem"]["statement"].endswith("= .replay"), "missing positive-row witness")
        for case in checks["disagreements"]:
            p = case["input"]
            first, second = p["ledger"]
            require(first["id"] == second["id"] and first["units"] != second["units"] and
                    p["request"] == second and second["units"] > 0 and
                    case["baseline"]["decision"] == "refuse" and
                    case["candidate"] == dict(case["baseline"], decision="replay"), "unexpected divergence")
            envelope = {k: p[k] for k in ("captured", "ledger", "request")}
            try:
                input_envelope(dict(envelope=envelope, sha256=digest(encode(envelope))))
            except ValueError as exc:
                require(str(exc) == ("duplicate ledger ID" if first["units"] else "zero-unit committed row"),
                        "wrong invalid ledger classification")
            else:
                raise ValueError("receipt verifier accepted conflicting rows")
        require(len(alt["decisions"]) == 20 and not any(d["changed"] for d in alt["decisions"]),
                "a signed outcome changed")


def check_uniform(data, modules):
    check_synthesis(data, modules)
    baseline, candidate = data["baseline"], data["candidate"]
    require(baseline["theorems"] == candidate["theorems"] and len(baseline["theorems"]) == 3,
            "different receipt propositions or axiom inventories")
    check_graph(baseline["graph"])
    diff = data["impact"]
    require(diff["changes"][DECIDE] == "definition", "missed changed implementation")
    for root in [*NAMES, REQUIREMENT, LINK]:
        require(any(c["declaration"] == DECIDE for c in diff["affected"][root]), f"lost dependency: {root}")
    history = diff["affected"][NAMES[1]]
    require(any(c["before"] == [NAMES[1], "AssuranceRuntime.Refunds.post", DECIDE] for c in history),
            "missing transitive impact")
    search = data["adequacy"]
    require((search["verdict"], search["probes"], search["differences"]) == ("counterexample", 126, 6),
            "unexpected bounded search")
    for case in search["disagreements"]:
        probe = case["input"]
        require(probe["history"] == [probe["request"]] and case["baseline"]["decision"] == "replay" and
                case["candidate"]["decision"] == "refuse", "unexpected disagreement outside exact retries")
    witness = search["witness"]
    probe = witness["input"]
    require(probe["captured"] == 1 and probe["history"] == [probe["request"]] and
            probe["request"]["units"] == 1 and probe["ledger"] == [], "unexpected shortest witness")
    require(witness["baseline"] == dict(before=1, after=1, decision="replay") and
            witness["candidate"] == dict(before=1, after=1, decision="refuse") and
            witness["candidateTheorem"]["retryLawRefuted"], "retry counterexample failed")
    same = compare([probe], [witness["baseline"]], [witness["baseline"]], None, None, None)
    require(same["verdict"] == "noWitnessWithinBound" and same["witness"] is None,
            "equal observations produced a witness")
    changed = [d for d in data["decisions"] if d["changed"]]
    require(len(data["decisions"]) == 20 and len(changed) == 2 and
            {(d["request"]["id"], d["sequence"]) for d in changed} == {("rest", 5), ("A", 3)} and
            all(d["original"]["decision"] == "replay" and d["projected"]["decision"] == "refuse"
                for d in changed), "incorrect historical impact")


def check_engine(data):
    engine = data["engine"]
    count = data["lawCount"]
    scopes = engine["scopes"]
    require(engine["schema"] == "assurance.adequacy/1" and engine["feasibleWitness"] == "baseline"
            and not engine["unresolved"] and len(engine["requirements"]) == count, "missing feasibility")
    reachable = scopes["fromEmpty"]
    require(reachable["probes"] == (126 if count == 3 else 2336), "wrong domain size")
    if count >= 6:
        require(reachable["status"] == "provedAgreement" and
                reachable["theorem"] == data["baseline"]["determinacy"] and
                not any(v["differences"] for v in reachable["comparisons"]), "lost agreement on histories")
        scope = scopes["suppliedLedger"]
        require(scope["probes"] == (160 if count == 6 else 800), "wrong supplied-ledger domain")
    else:
        scope = reachable
    require(scope["status"] == "checkedDisagreement" and scope["selected"] == data["synthesis"]["selected"],
            "wrong scoped verdict")
    for result, alt in zip(scope["comparisons"], data["synthesis"]["alternatives"], strict=True):
        require(result["implementation"] == alt["name"] and result["witness"] == alt["adequacy"]["witness"]
                and result["disagreements"] == alt["adequacy"]["disagreements"], "misbound comparison")


def benchmark_summary(directory):
    stages = []
    for name in ("refund-impact", "refund-five", "refund-six", "refund-seven"):
        report = directory / (name + ".json")
        data = read(report)
        check_engine(data)
        alts = data["synthesis"]["alternatives"]
        scopes = {k: dict(status=s["status"], probes=s["probes"],
                          differences=[r["differences"] for r in s["comparisons"]])
                  for k, s in data["engine"]["scopes"].items()}
        stages.append(dict(laws=data["lawCount"], report=report.name, sha256=digest(report.read_bytes()),
                           proposals=data["synthesis"]["enumerated"], alternatives=len(alts), scopes=scopes,
                           signedInputs=len(data["decisions"]),
                           changedProjections=[sum(d["changed"] for d in a["decisions"]) for a in alts]))
    require([s["laws"] for s in stages] == [3, 5, 6, 7], "wrong refund benchmark stages")
    with (directory / "refund-benchmark.json").open("x", encoding="utf-8", newline="\n") as stream:
        json.dump(dict(schema="assurance.refund-benchmark/1", stages=stages), stream, indent=2)
        stream.write("\n")


def main(directory):
    for flags, filename, folder, check in [
        ([], "refund-impact.json", "refund-candidates", check_uniform),
        (["--conditional"], "refund-five.json", "five-candidates", check_conditional),
        (["--persistent"], "refund-six.json", "six-candidates",
         lambda data, modules: check_persistent(data, modules, read(directory / "refund-five.json"))),
        (["--reject-zero"], "refund-seven.json", "seven-candidates",
         lambda data, modules: check_seven(data, modules, read(directory / "refund-six.json"))),
    ]:
        report, modules = directory / filename, directory / folder
        subprocess.run([sys.executable, "-B", "runtime/refund_adequacy.py", *flags,
                        "--receipts", directory / "refunds", "--output", report, "--emit-dir", modules],
                       check=True, cwd=PROJECT)
        data = read(report)
        check_engine(data)
        check(data, modules)
    benchmark_summary(directory)


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
