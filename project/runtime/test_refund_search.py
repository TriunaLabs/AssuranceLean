"""Fast benchmark of proposal generation against fresh Lean observations.

This stage checks screening, not proof admission. test_refund_adequacy.py kernel-checks
the generated gates and certifies disagreement on both sides of the comparison.
"""
import argparse
import json
import os
from pathlib import Path

from records import encode, require
from refund_adequacy import probes, supplied_ledgers, supplied_pairs, run
from refund_synthesis import conditional_candidates, enumerate_candidates


def benchmark():
    run(["lake", "build", "+AssuranceLean.Dependencies", "+AssuranceRuntime.RefundRequirement"], os.environ)
    one = list(supplied_ledgers(3))
    many = list(supplied_pairs(3))
    short = list(probes(2))
    histories = list(probes(3, 3))
    inputs = short + histories + one + many
    result = run(["lake", "env", "lean", "--run", "Tests/RefundBehavior.lean"], os.environ,
                 encode(inputs).decode() + "\n")
    _, raw = result.splitlines()
    data = json.loads(raw)
    labels, outputs, features = data["decisions"], data["outcomes"], data["features"]
    require(len(outputs) == len(features) == len(inputs), "incomplete baseline")
    rows = {}
    for n, size, seed_rows, total, rejected_count, expected in [
        (3, len(short), 0, 27, 23, [6, 96, 102]),
        (5, len(histories), 0, 114, 81, [2, 2, 6, 6, 8]),
        (6, len(histories) + len(one), 1, 114, 90, [2, 6, 8]),
        (7, len(histories) + len(one) + len(many), 2, 306, 202, [8, 16]),
    ]:
        start = 0 if n == 3 else len(short)
        cases = inputs[start:start + size]
        observed = outputs[start:start + size]
        if n == 3:
            maps, rejected, _ = enumerate_candidates(labels, cases, observed)
            signatures = [tuple(i for i, row in enumerate(observed) if m[row["decision"]] != row["decision"])
                          for m in maps]
            equivalent = [sig for sig in signatures if not sig]
            signatures = [sig for sig in signatures if sig]
        else:
            specs, rejected, equivalent = conditional_candidates(
                labels, cases, observed, features[start:start + size], law_count=n)
            signatures = [item["changes"] for item in specs]
        counts = sorted(map(len, signatures))
        require(counts == expected and len(rejected) == rejected_count and
                len(signatures) + len(rejected) + len(equivalent) == total, f"search drift at {n} rules")
        for indices in signatures:
            require(all(len(cases[i]["ledger"]) == seed_rows for i in indices), "unexpected domain")
        rows[n] = dict(inputs=size, proposals=total, screenedOut=len(rejected), grouped=len(equivalent),
                       predictedDifferences=counts)
    return dict(schema="assurance.refund-screen/1", stage="screeningOnly", results=rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    path = parser.parse_args().output
    if path.exists():
        parser.error("choose a fresh output path")
    output = benchmark()
    with path.open("x", encoding="utf-8", newline="\n") as file:
        json.dump(output, file, indent=2)
        file.write("\n")
    print(json.dumps(output))
