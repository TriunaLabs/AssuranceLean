"""Independently exercise the projected scores and the selected programs on synthetic stores."""
import argparse
from pathlib import Path
import tempfile

import event_review
from records import digest, encode, read, require, write
from semantic_review import COMMITS, measure
from test_requirement_correctness import expected, observe
from test_transactional_review import profile
from test_transaction_variants import INSERT, PUBLISH, Worker
from transactional_review import ReviewStore, connect


def stress(program):
    # Extra-contract challenge: a fresh ticket with a pre-existing receipt.
    if isinstance(program, list):
        return measure(program)[COMMITS.index(((1, 1), "pending", True))]
    policy = event_review.Policy(tuple(program["vetoes"]), program["immediate"])
    return policy.accepts(1, 1, "pending", True)


def replay(name, data, picks, folder):
    scope = profile(name)[0].scope
    risks, targets = {}, set()
    for kind, cases in data["cases"].items():
        for case, pick in zip(cases, picks[kind], strict=True):
            for i, (win, c) in enumerate(zip(case["winners"], pick["candidates"], strict=True)):
                idx = win["target"]
                require((i, idx, win["edits"]) == (c["position"], c["target"], c["edits"]), "changed tie set")
                if idx not in risks:
                    risks[idx] = stress(data["programs"][idx]["program"])
                require(c["score"][0] == int(risks[idx]), "receipt challenge disagrees with model")
            w = case["winners"][pick["selected"]]
            require(w["target"] == pick["target"] and w["edits"] == pick["edits"]
                    and pick["program"] == data["programs"][w["target"]]["program"], "wrong selected target")
            targets.add(w["target"])
    with connect(folder / "rows.sqlite", initialize=True) as sql, \
            event_review.connect(folder / "stream.sqlite", initialize=True) as log:
        for i in sorted(targets):
            program = data["programs"][i]["program"]
            for j, path in enumerate(data["probes"]):
                episode = f"selection-{i}-{j}"
                if isinstance(program, list):
                    store = ReviewStore(Worker(sql, {INSERT: program[0], PUBLISH: program[1]}), scope, episode)
                else:
                    policy = event_review.Policy(tuple(program["vetoes"]), program["immediate"])
                    store = event_review.Stream(log, scope, episode, policy)
                require(observe(store, name, path) == expected(path), "selected implementation regressed")
    return dict(targets=sorted(targets), checkedHistories=len(targets)*len(data["probes"]),
                stressTested=len(risks), admittedDuplicate=sorted(k for k, v in risks.items() if v),
                selectedWithRisk=sorted(k for k in targets if risks[k]), evidence=digest(encode(picks)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("synthesis", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    picks = read(args.output / "selection.json")["profiles"]
    results = {}
    for name, choices in picks.items():
        data = read(args.synthesis / (name+".json"))
        require(data["profile"] == name, "wrong profile")
        with tempfile.TemporaryDirectory() as folder:
            results[name] = replay(name, data, choices, Path(folder))
    write(args.output / "observations.json", results)
    print("Replayed selected targets", {k: v["checkedHistories"] for k, v in results.items()})


if __name__ == "__main__":
    main()
