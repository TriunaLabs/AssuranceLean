"""End-to-end and graph regression controls for the local refund comparison."""
from copy import deepcopy
from pathlib import Path
import subprocess
import sys

from records import digest, read, require
from refund_adequacy import DECIDE, LINK, NAMES, PROJECT, REQUIREMENT, compare
from refund_synthesis import decision_maps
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


def main(directory):
    report = directory / "refund-impact.json"
    modules = directory / "refund-candidates"
    subprocess.run([sys.executable, "-B", "runtime/refund_adequacy.py", "--receipts", directory / "refunds",
                    "--output", report, "--emit-dir", modules], check=True, cwd=PROJECT)
    data = read(report)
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


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
