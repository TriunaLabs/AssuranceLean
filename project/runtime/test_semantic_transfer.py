"""Replay checked relational knowledge against independently projected event streams."""
import argparse
from contextlib import closing
from functools import partial
from pathlib import Path
import sqlite3
import tempfile

import event_review as stream
import knowledge as bank
from records import digest, encode, read, require, write
from semantic_review import catalog, measure, signature
from test_knowledge import CONTRACT, WORKSPACE, binding
from test_structural_repairs import trace
from test_transaction_variants import WRITER_PROGRAMS
from test_transactional_review import decode, profile, run, recover

SCHEMA = "review-inputs-42-v1"


def experiment(name, policy, schedules, full):
    factory = partial(stream.Stream, policy=policy)
    scopes = {name: profile(name)[0].scope}
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / "events.sqlite"
        runs = run(path, schedules, scopes, factory=factory, connection=stream.connect,
                   owner_connection=stream.connect, writers=WRITER_PROGRAMS, rounds=int(full))
        profiles = recover(path, runs, schedules, scopes, factory=factory, connection=stream.connect)
        return profiles[name]


def index(db, source):
    validation = read(source / "validation.json")
    require("KnowledgeReplay" in validation["kernelChecked"], "missing knowledge proof")
    path = source / "knowledge.sqlite"
    require(digest(path.read_bytes()) == validation["sha256"]["knowledge.sqlite"], "changed registry")
    with closing(sqlite3.connect(path.resolve().as_uri()+"?mode=ro", uri=True)) as original:
        for key, in original.execute("SELECT id FROM discovery ORDER BY id"):
            record = bank.get(original, key)
            values = list(measure(record["sql"]))
            bank.put(db, dict(**record, original=key, implementation="relational",
                              behavior=dict(version=SCHEMA, values=values)))


def direction(db, target, schedules, directory, pins):
    matches, outputs = [], []
    origin = "research" if target == "prior-use" else "prior-use"
    for values, policy in sorted(catalog().items()):
        behavior = dict(version=SCHEMA, values=list(values))
        candidates = list(bank.semantic_candidates(db, WORKSPACE, CONTRACT, target, behavior))
        candidates = [(key, r) for key, r in candidates if r["implementation"] == "relational"]
        if not candidates:
            continue
        # Group by observed behavior BEFORE using a source's finding or trial number.
        require(all(r["profile"] == origin for _, r in candidates), "unexpected source")
        findings = [r["finding"] for _, r in candidates]
        full = any(f["kind"] == "bounded" for f in findings)
        require(all((f["kind"] == "bounded") == full for f in findings), "conflicting source findings")
        ids = list(range(len(schedules))) if full else sorted({schedules.index(tuple(f["operations"])) for f in findings})
        actual = experiment(target, policy, [schedules[j] for j in ids], full)
        slot = len(outputs)
        filename = f"{target}-{slot}.json"
        write(directory / filename, actual)
        program = dict(vetoes=list(policy.vetoes), immediate=policy.immediate)
        finding = dict(kind="bounded" if full else "counterexample", schedules=ids)
        record = dict(workspace=WORKSPACE, contract=CONTRACT, profile=target, implementation="event-stream",
                      program=program, finding=finding, behavior=behavior, proof=digest(encode(actual)))
        dst = bank.put(db, record)
        outputs.append(dict(program=program, observations=filename, schedules=ids, full=full, destination=dst))
        for src, r in candidates:
            dependency = ["contract", origin+"-catalog", target+"-stream"]
            if full or "republish" in r["finding"]["operations"]:
                dependency.append(target+"-publication")
            application = bank.propose_semantic(db, src, dst, [digest(encode(pins[k])) for k in dependency])
            matches.append(dict(trial=r["trial"], source=src, application=application, slot=slot,
                                sql=r["sql"], values=r["behavior"]["values"], deps=dependency))
    matches.sort(key=lambda x: x["trial"])
    require([x["trial"] for x in matches] == list(range(113)), "incomplete or ambiguous transfer")
    return dict(matches=matches, outputs=outputs)


def controls():
    # Removing the revision veto agrees on clean approvals, but fails after republication.
    a = stream.Policy(("moved", "spent"), True)
    b = stream.Policy(("spent",), True)
    require(a.accepts(0, 0, "pending", False) == b.accepts(0, 0, "pending", False)
            and signature(a) != signature(b), "missed stale-write counterexample")
    require(signature(a) != signature(stream.Policy(a.vetoes, False)), "missed delayed reopening")
    invalid = list(signature(a))
    invalid[0] = True
    require(tuple(invalid) not in catalog(), "accepted a commit without a ticket")


def check_release(directory):
    data = read(directory / "manifest.json")
    validation = read(directory / "validation.json")
    for file, sha in validation["sha256"].items():
        require(digest((directory / file).read_bytes()) == sha, "changed semantic evidence")
    pins = data["pins"]
    ids = [m["application"] for p in data["profiles"].values() for m in p["matches"]]
    with closing(bank.connect(directory / "semantic.sqlite")) as db:
        db.execute("BEGIN IMMEDIATE")
        snap = data["snapshots"][-1]
        require(sorted(k for k in ids if bank.eligible(db, k, snap["tick"])) == snap["active"],
                "release disagrees with proof")
        require(not bank.eligible(db, snap["active"][0], 5), "stale clock")
        index = {digest(encode(p)): p for p in pins.values()}
        changed = bank.advance(db, 5, [("challenge", pins["research-catalog"], 5, 6)], index)
        require(changed["reopened"] == snap["active"] and not changed["active"], "source challenge ignored")
        require(bank.advance(db, 6, [], index)["restored"] == snap["active"], "expiry ignored")
        require(not bank.advance(db, 10, [], index)["active"], "expired contract still active")
        db.rollback()
    print("Semantic release checked after restart, challenge and expiry")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="checked knowledge directory")
    parser.add_argument("output", type=Path)
    parser.add_argument("--check-release", action="store_true")
    args = parser.parse_args()
    if args.check_release:
        return check_release(args.output)
    args.output.mkdir(exist_ok=False)
    controls()
    schedules = [tuple(map(decode, ops)) for ops in read(args.source.parent / "variants" / "work.json")]
    artifact = digest(Path(stream.__file__).read_bytes())
    pins = {"contract": binding("common", "probe-contract", digest(Path(__file__).with_name("semantic_review.py").read_bytes()))}
    for name in ("research", "prior-use"):
        pins[name+"-catalog"] = binding(name, "catalog", digest((args.source.parent / "structural" / f"{name}.json").read_bytes()))
        pins[name+"-stream"] = binding(name, "stream", artifact)
        pins[name+"-publication"] = binding(name, "republish", artifact)
    with closing(bank.connect(args.output / "semantic.sqlite")) as db, db:
        index(db, args.source)
        results = {name: direction(db, name, schedules, args.output, pins) for name in ("research", "prior-use")}
        initial = [("support", p, 1, 10) for p in pins.values()]
        phases = [(1, initial), (2, [("challenge", pins["prior-use-publication"], 2, 3)]),
                  (3, []), (4, [("retire", pins["research-stream"], 4, 0)])]
        snapshots = [bank.advance(db, tick, arrivals, {digest(encode(p)): p for p in pins.values()})
                     for tick, arrivals in phases]
        require(not bank.eligible(db, results["prior-use"]["matches"][0]["application"], 4),
                "semantic proposal active before proof")
    write(args.output / "manifest.json", dict(profiles=results, pins=pins, snapshots=snapshots))
    print("Semantic transfers", [(k, len(v["matches"]), len(v["outputs"])) for k, v in results.items()])


if __name__ == "__main__":
    main()
