"""Search the real synthetic stores for short violations without consulting past verdicts."""
import argparse
from collections import Counter, deque
from pathlib import Path
import tempfile

import event_review
from records import digest, read, require, write
from test_transactional_review import create, perform, profile
from test_transaction_variants import INSERT, PUBLISH, Worker
from test_universal_transfer import capped
from transactional_review import ReviewStore, connect


def histories(publications):
    """Breadth first, up to one ticket per reviewer and a bounded writer.
    Search is only a witness generator. A miss is a proof obligation."""
    queue = deque([()])
    while queue:
        path = queue.popleft()
        if path:
            yield path
        if "withdraw" not in path and path.count("republish") < publications:
            for op in ("withdraw", "republish"):
                queue.append(path + (op,))
        for who in ("alice", "bob"):
            for action in ("read", "commit"):
                op = who + "." + action
                if op not in path:
                    queue.append(path + (op,))
                    break


def expected(path):
    phase, epoch, copies, receipt = "pending", 0, {}, None
    result = []
    for op in path:
        if "." not in op:
            epoch += 1
            if op == "withdraw":
                phase = "reopened"
            ok = True
        else:
            actor, action = op.split(".")
            if action == "read":
                ok = phase == "pending"
                copies[actor] = epoch if ok else None
            else:
                issued = copies.pop(actor)
                ok = phase == "pending" and issued == epoch and receipt is None
                if ok:
                    phase, receipt = "approved", [actor, issued]
        result.append([ok, phase, receipt])
    return result


def observe(store, name, path):
    create(store, name)
    copies, result = {}, []
    for op in path:
        reply = perform(store, name, op, copies)
        state = store.snapshot()
        result.append([bool(reply), state["phase"], state["receipt"]])
    return result


def find(factory, name, publications):
    for i, path in enumerate(histories(publications)):
        actual = observe(factory(str(i)), name, path)
        required = expected(path)
        if required == actual:
            continue
        require(actual[:-1] == required[:-1], "earlier mismatch missed")
        if path[-1] == "withdraw":
            cause = "delayed reopening"
        elif required[-1][0]:
            cause = "refused fresh commit"
        elif required[-1][2]:
            cause = "second receipt"
        else:
            cause = "stale commit"
        return dict(path=list(path), required=required, actual=actual, cause=cause)
    return None


def direction(directory, source, target, info):
    left, right = profile(source)[0].scope, profile(target)[0].scope
    findings = []
    with connect(directory / (source+".sqlite"), initialize=True) as sql, \
            event_review.connect(directory / (target+"-stream.sqlite"), initialize=True) as log:
        for slot, out in enumerate(info["outputs"]):
            program = out["program"]
            policy = event_review.Policy(tuple(program["vetoes"]), program["immediate"])
            def factory(key):
                return event_review.Stream(log, right, f"{slot}-{key}", policy)
            findings.append(find(factory, target, 1))
        trials = []
        for i, m in enumerate(info["matches"]):
            require(m["trial"] == i, "catalog order")
            f = findings[m["slot"]]
            if f is not None:
                db = Worker(sql, dict(zip((INSERT, PUBLISH), m["sql"], strict=True)))
                actual = observe(ReviewStore(db, left, f"trial-{i}"), source, f["path"])
                require(actual == f["actual"], "SQL did not reproduce the stream violation")
            trials.append(f)
        limited = Worker(sql, {INSERT: capped(2)})
        extra = find(lambda k: ReviewStore(limited, left, "extra-"+k), source, 3)
        require(extra is not None, "missing revision-bound control")
        return dict(source=source, target=target, trials=trials, policies=findings, capped=extra)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("semantic", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.mkdir(exist_ok=False)
    manifest = args.semantic / "manifest.json"
    require(digest(manifest.read_bytes()) == read(args.semantic / "validation.json")["sha256"]["manifest.json"],
            "changed semantic catalog")
    profiles = read(manifest)["profiles"]
    with tempfile.TemporaryDirectory() as folder:
        results = {b: direction(Path(folder), a, b, profiles[b])
                   for a, b in [("prior-use", "research"), ("research", "prior-use")]}
    write(args.output / "search.json", results)
    for name, data in results.items():
        print(name, Counter(f["cause"] if f else "proof required" for f in data["trials"]), data["capped"])


if __name__ == "__main__":
    main()
