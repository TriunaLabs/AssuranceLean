"""Revalidate the complete v1 catalog against real reconsideration histories.
The stress flags and original source verdicts are never inputs to the search.
"""
import argparse
from collections import Counter, deque
from pathlib import Path
import tempfile

import event_review
from records import encode, require, write
from test_transactional_review import create, perform, profile
from test_transaction_variants import INSERT, PUBLISH, Worker
from test_universal_repairs import checked, search
from transactional_review import ReviewStore, connect

FAMILIES = ("sql", "log", "control")


def histories():
    """Breadth first over supported reviews, one ticket per actor. Keep
    histories containing the new call. Only a Lean proof can clear a miss."""
    queue = deque([((), "pending", 0, None, {}, [])])
    while queue:
        path, phase, epoch, receipt, copies, expected = queue.popleft()
        if epoch:
            yield path, expected
        if len(path) >= 5:
            continue
        if phase == "approved":
            queue.append((path+("reconsider",), "pending", epoch+1, receipt, {},
                          expected+[[True, "pending", receipt]]))
        for actor in ("alice", "bob"):
            if actor in copies:
                remaining = copies.copy()
                issued = remaining.pop(actor)
                ok = phase == "pending" and issued == epoch and receipt is None
                next_phase = "approved" if ok else phase
                next_receipt = [actor, issued] if ok else receipt
                queue.append((path+(actor+".commit",), next_phase, epoch, next_receipt, remaining,
                              expected+[[ok, next_phase, next_receipt]]))
            elif phase == "pending" and actor+".read" not in path:
                queue.append((path+(actor+".read",), phase, epoch, receipt, {**copies, actor: epoch},
                              expected+[[True, phase, receipt]]))


def observe(store, name, path):
    create(store, name)
    tokens, observations = {}, []
    for op in path:
        if op == "reconsider":
            ok = store.reconsider(store.snapshot()["revision"])
        else:
            ok = perform(store, name, op, tokens)
        state = store.snapshot()
        observations.append([ok, state["phase"], state["receipt"]])
    return observations


def controls(store, name):
    create(store, name)
    require(not store.reconsider(0), "unapproved return")
    other = store.read("bob")
    require(store.commit("alice", store.read("alice")), "control failed to approve")
    old = store.snapshot()
    require(not store.reconsider(1) and store.snapshot() == old, "stale reconsideration")
    require(store.reconsider(0), "supported approval did not return")
    state = store.snapshot()
    require(state == dict(old, phase="pending", revision=1, copies={}), "changed original receipt or evidence")
    require(not store.commit("bob", other) and not store.reconsider(1), "stale copy or repeated return")
    perform(store, name, "withdraw", {})
    require(not store.reconsider(2) and store.snapshot()["phase"] == "reopened", "withdrawal bypass")
    return store.snapshot()


def run(name, catalog, selected, folder):
    scope = profile(name)[0].scope
    ids = [w["target"] for family in FAMILIES for case in catalog["cases"][family] for w in case["winners"]]
    chosen = [item["target"] for family in FAMILIES for item in selected[family]]
    unique = sorted(set(ids))
    require(set(chosen) <= set(unique), "selected program outside original catalog")
    examples = list(histories())
    require(examples, "empty search")
    cache, programs, cases = {}, [], []
    with connect(folder / "rows.sqlite", initialize=True) as rows, \
            event_review.connect(folder / "events.sqlite", initialize=True) as log:
        def factory(program, key):
            if isinstance(program, list):
                db = Worker(rows, {INSERT: program[0], PUBLISH: program[1]})
                return ReviewStore(db, scope, key)
            p = event_review.Policy(tuple(program["vetoes"]), program["immediate"])
            return event_review.Stream(log, scope, key, p)

        def measure(program):
            key = encode(program)
            if key not in cache:
                idx = len(programs)
                failure = None
                for j, (path, expected) in enumerate(examples):
                    store = factory(program, f"evolution-{idx}-{j}")
                    actual = observe(store, name, path)
                    if actual != expected:
                        require(actual[:-1] == expected[:-1], "missed an earlier divergence")
                        failure = dict(path=path, required=expected, actual=actual)
                        break
                cache[key] = (idx, failure is None)
                programs.append(dict(program=program, failure=failure, executions=j+1))
            return cache[key]

        for prior_id in unique:
            src = catalog["programs"][prior_id]["program"]
            original, _ = measure(src)
            result = search(src, measure)
            cases.append(dict(priorId=prior_id, original=original, **result))
        baseline = [[INSERT, PUBLISH], dict(immediate=True, vetoes=["moved", "spent"])]
        saved = [controls(factory(p, "control"), name) for p in baseline]
    with connect(folder / "rows.sqlite") as rows, event_review.connect(folder / "events.sqlite") as log:
        for p, state in zip(baseline, saved, strict=True):
            store = factory(p, "control")
            require(store.history()[-1]["state"] == state == store.snapshot(), "recovery mismatch")
    return dict(profile=name, allTargets=ids, selectedTargets=chosen, programs=programs,
                histories=len(examples), cases=cases)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("synthesis", type=Path)
    parser.add_argument("selection", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.mkdir(exist_ok=False)
    previous = checked(args.selection, "selection.json")["profiles"]
    for name in ("research", "prior-use"):
        catalog = checked(args.synthesis, name+".json")
        require(catalog["profile"] == name, "wrong domain")
        with tempfile.TemporaryDirectory() as folder:
            data = run(name, catalog, previous[name], Path(folder))
        write(args.output / (name+".json"), data)
        print(name, len(data["cases"]), "programs", len(data["programs"]), "including candidates",
              Counter(c["cost"] for c in data["cases"]), "selected failures",
              [c["priorId"] for c in data["cases"] if c["cost"] and c["priorId"] in data["selectedTargets"]])


if __name__ == "__main__":
    main()
