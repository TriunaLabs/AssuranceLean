"""Look for a probe-compatible SQL boundary, then reproduce its first disagreement on disk."""
import argparse
from contextlib import ExitStack
from pathlib import Path
import tempfile

import event_review
from records import require, write
from semantic_review import measure, signature
from test_transactional_review import create, perform, profile
from test_transaction_variants import INSERT, PUBLISH, Worker
from transactional_review import ReviewStore, connect


def capped(n):
    return INSERT.replace(" ON CONFLICT", f" AND c.current<={n} ON CONFLICT")


def replay(source, target, policy, limit, publications):
    with tempfile.TemporaryDirectory() as folder, ExitStack() as stack:
        sql = stack.enter_context(connect(Path(folder) / "rows.sqlite", initialize=True))
        log = stack.enter_context(event_review.connect(Path(folder) / "events.sqlite", initialize=True))
        left = ReviewStore(Worker(sql, {INSERT: capped(limit)}), profile(source)[0].scope, "rows")
        right = event_review.Stream(log, profile(target)[0].scope, "log", policy)
        create(left, source)
        create(right, target)
        a, b = {}, {}
        history = []
        for op in ["republish"] * publications + ["alice.read", "alice.commit"]:
            x = perform(left, source, op, a)
            y = perform(right, target, op, b)
            history.append(dict(op=op, relational=x, stream=y))
            if x != y:
                break
        return history


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    directory = parser.parse_args().output
    directory.mkdir(exist_ok=False)
    policy = event_review.Policy(("moved", "spent", "approved", "reopened"), True)
    reference = signature(policy)
    require(measure((INSERT, PUBLISH)) == reference, "control changed")
    limit = next(n for n in range(9) if measure((capped(n), PUBLISH)) == reference)
    witnesses = {}
    for source, target in [("research", "prior-use"), ("prior-use", "research")]:
        for count in range(10):
            history = replay(source, target, policy, limit, count)
            if history[-1]["relational"] != history[-1]["stream"]:
                require(history[-1] == dict(op="alice.commit", relational=False, stream=True),
                        "unexpected divergence")
                witnesses[target] = dict(source=source, publications=count, history=history)
                break
        require(target in witnesses, "missing witness")
    write(directory / "witnesses.json", dict(sql=[capped(limit), PUBLISH], ceiling=limit,
          probes=list(reference), witnesses=witnesses))
    print("Probe-compatible ceiling", limit, "first disagreement", witnesses)


if __name__ == "__main__":
    main()
