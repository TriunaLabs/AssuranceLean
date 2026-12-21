"""Run the concurrent-review workloads on disk. Export committed transitions to Lean."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack
from dataclasses import asdict
import json
from pathlib import Path
import sqlite3
from threading import Barrier, Event

from demo_revalidation import profile
from records import digest, encode, read, require
from transactional_review import ReviewStore, connect


PROFILES = {"research": ((1, 12), (2, 13)), "prior-use": ((8, 42), (9, 41))}
ACTORS = ("alice", "bob")
WRITERS = [(), *((x, "notify") for x in ("correctFirst", "correctSecond", "reassign", "withdraw", "deadline")),
           ("withdraw", "notify", "second")]


def decode(op):
    if op == "notify":
        return op
    (kind, fields), = op.items()
    return fields["event"] if kind == "publish" else fields["actor"] + "." + kind


def create(store, name):
    expected, _ = PROFILES[name]
    store.create(expected, (1, expected[0]), (1, expected[1]), start=16, expiry=20)


def perform(store, name, event, copies):
    if "." in event:
        actor, action = event.split(".")
        if action == "read":
            copies[actor] = store.read(actor)
            return copies[actor] is not None
        require(action == "commit", "invalid reviewer operation")
        return store.commit(actor, copies.pop(actor))
    if event == "notify":
        return store.notify()
    head = store.snapshot()
    data = head["data"]
    expected, other = PROFILES[name]
    if event == "correctFirst":
        data["left"][1] = other[0]
    elif event == "correctSecond":
        data["right"][1] = other[1]
    elif event == "reassign":
        data["right"][0] = 2
    elif event == "withdraw":
        data["right"] = None
    elif event == "deadline":
        data["tick"] = 20
    elif event == "second":
        data["right"] = [1, expected[1]]
    elif event != "republish":
        raise ValueError(event)
    return store.publish(head["revision"], **data)


def live(path, scope, episode, writer, pool, *, writer_first, connection=connect, factory=ReviewStore):
    """The barrier puts both copies in flight before racing the commits and writer."""
    gate = Barrier(3, timeout=30)
    inside_writer = Event()
    attempting = {a: Event() for a in ACTORS}

    def hold():
        # Run inside SQLite, after updating the evidence and before COMMIT.
        inside_writer.set()
        require(all(sig.wait(10) for sig in attempting.values()), "reviewers did not contend")
        return 0

    def worker(actor):
        with connection(path) as db:
            store = factory(db, scope, episode)
            copies, results = {}, {}
            if actor:
                op = actor + ".read"
                results[op] = perform(store, scope.profile, op, copies)
            elif writer_first:
                db.create_function("hold_writer", 0, hold)
                db.execute("CREATE TEMP TRIGGER hold BEFORE INSERT ON tx_log BEGIN SELECT hold_writer(); END")
            gate.wait()
            if actor and writer_first:
                require(inside_writer.wait(15), "writer did not acquire lock")
                def observe(statement):
                    if statement == "BEGIN IMMEDIATE":
                        attempting[actor].set()
                db.set_trace_callback(observe)
            for op in [actor + ".commit"] if actor else writer:
                results[op] = perform(store, scope.profile, op, copies)
            return results

    futures = [pool.submit(worker, actor) for actor in (*ACTORS, None)]
    results = {op: value for f in futures for op, value in f.result().items()}
    require(all(results[a + ".read"] for a in ACTORS), "reviewers did not both acquire a copy")
    return results


def run(path, schedules, scopes, *, connection=connect, writers=WRITERS, rounds=4,
        factory=ReviewStore, owner_connection=connect):
    runs = []
    with ExitStack() as stack:
        owner = stack.enter_context(owner_connection(path, initialize=True))
        connections = {actor: stack.enter_context(connection(path)) for actor in (*ACTORS, "writer")}
        pool = stack.enter_context(ThreadPoolExecutor(max_workers=3))
        for name, scope in scopes.items():
            print("SQLite schedules and live races", name, flush=True)
            for i, schedule in enumerate(schedules):
                episode = f"schedule-{i}"
                observer = factory(owner, scope, episode)
                create(observer, name)
                workers = {k: factory(db, scope, episode) for k, db in connections.items()}
                copies, results, observations = {}, {}, [observer.snapshot()]
                for event in schedule:
                    actor = event.split(".")[0] if "." in event else "writer"
                    results[event] = perform(workers[actor], name, event, copies)
                    observations.append(observer.snapshot())
                runs.append((name, episode, schedule, results, digest(encode(observations)), False))
            for i, writer in enumerate(writers * rounds):
                episode = f"live-{i}"
                create(factory(owner, scope, episode), name)
                forced = bool(writer) and i < len(writers)
                results = live(path, scope, episode, writer, pool, writer_first=forced,
                               connection=connection, factory=factory)
                runs.append((name, episode, writer, results, None, forced))
    return runs


def recover(path, runs, schedules, scopes, *, factory=ReviewStore, connection=connect):
    """Use a new connection after all writers exit. Recover the committed order,
    not worker submission order or a wall-clock sort."""
    valid = set(schedules)
    profiles = {name: dict(scope=asdict(scope), states=[], edges=[], runs=[]) for name, scope in scopes.items()}
    with connection(path) as db:
        require(db.execute("PRAGMA integrity_check").fetchall() == [("ok",)], "SQLite integrity")
        require(not db.execute("PRAGMA foreign_key_check").fetchall(), "foreign key failure")
        for name, episode, plan, results, observed, forced in runs:
            data = profiles[name]
            rows = factory(db, scopes[name], episode).history()
            if observed:
                require(digest(encode([r["state"] for r in rows])) == observed, "reader saw a different state")
            require(rows[0]["action"] == "create", "no initial state")
            writer = iter(e for e in plan if "." not in e)
            steps, ids = [], []
            state = rows[0]["state"]
            if not data["states"]:
                data["states"].append(state)
            require(data["states"][0] == state, "inconsistent start")
            prev = 0
            for row in rows[1:]:
                actor, action, after = row["actor"], row["action"], row["state"]
                if actor is not None:
                    op = actor + "." + action
                    expected = actor in after["copies"] if action == "read" else state["receipt"] != after["receipt"]
                    require(results[op] is expected, "operation result differs from commit")
                else:
                    op = next(writer)
                    require(action == ("notify" if op == "notify" else "publish"), "unexpected writer action")
                    require(results[op] == (None if op == "notify" else after["revision"]), "writer result")
                steps.append(op)
                if after not in data["states"]:
                    data["states"].append(after)
                current = data["states"].index(after)
                edge = (prev, op, current)
                if edge not in data["edges"]:
                    data["edges"].append(edge)
                ids.append(data["edges"].index(edge))
                state, prev = after, current
            require(next(writer, None) is None and tuple(steps) in valid, "illegal committed order")
            require(not observed or tuple(steps) == plan, "wrong scheduled order")
            if forced:
                require(steps[2] == plan[0], "writer did not win")
            data["runs"].append(dict(episode=episode, edges=ids, writerFirst=forced))
    return profiles


def failure_controls(path, scopes):
    """Force rollback, observe an uncommitted publication, and test copy isolation."""
    with connect(path, initialize=True) as db, connect(path) as other:
        a = ReviewStore(db, scopes["research"], "control")
        peer = ReviewStore(other, scopes["research"], "control")
        b = ReviewStore(other, scopes["prior-use"], "control")
        create(a, "research")
        create(b, "prior-use")
        token = a.read("alice")
        require(not b.commit("alice", token) and not peer.commit("bob", token), "cross-boundary token")
        require(not peer.commit("alice", "changed"), "altered copy")
        # This revision changes no values and leaves the case pending.
        # A check of the phase or the current values alone would accept it.
        old = b.read("alice")
        b.publish(0, **b.snapshot()["data"])
        require(b.snapshot()["phase"] == "pending" and not b.commit("alice", old),
                "same-value publication did not invalidate revision")
        require(b.commit("alice", b.read("alice")), "fresh copy failed")
        for action in ("commit", "publish"):
            before = peer.history()
            db.execute("CREATE TEMP TRIGGER inject BEFORE INSERT ON tx_log "
                       "BEGIN SELECT RAISE(ABORT,'injected failure'); END")
            try:
                if action == "commit":
                    a.commit("alice", token)
                else:
                    perform(a, "research", "withdraw", {})
            except sqlite3.IntegrityError as exc:
                require(str(exc) == "injected failure", "unexpected rollback")
            else:
                raise AssertionError("fault did not abort")
            db.execute("DROP TRIGGER inject")
            require(peer.history() == before, "partial write after failure")
            if action == "commit":
                require(peer.commit("alice", token) and not a.commit("alice", token), "retry duplicated receipt")

        # Hold the publisher between updating both tables and committing the log.
        entered, release = Event(), Event()

        def pause():
            entered.set()
            require(release.wait(30), "reader did not run")
            return 0

        def publish():
            with connect(path) as writer:
                writer.create_function("pause_writer", 0, pause)
                writer.execute("CREATE TEMP TRIGGER pause BEFORE INSERT ON tx_log BEGIN SELECT pause_writer(); END")
                perform(ReviewStore(writer, scopes["research"], "control"), "research", "withdraw", {})

        with ThreadPoolExecutor(max_workers=1) as pool:
            pending = pool.submit(publish)
            try:
                require(entered.wait(30), "writer did not pause")
                require(peer.snapshot() == before[-1]["state"], "dirty read")
            finally:
                release.set()
            pending.result()
        head = peer.snapshot()
        require(head["revision"] == 1 and head["phase"] == "reopened" and head["data"]["right"] is None
                and head["receipt"] == ["alice", 0], "non-atomic reopening")
        try:
            a.publish(0, **before[-1]["state"]["data"])
        except ValueError as exc:
            require(str(exc) == "stale writer", "unexpected error")
        else:
            raise AssertionError("lost update")
        require(peer.snapshot() == head, "stale writer changed head")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("schedules", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    out = args.output
    out.mkdir(parents=True, exist_ok=False)
    schedules = [tuple(map(decode, ops)) for ops in read(args.schedules)["work"]]
    require(len(schedules) == len(set(schedules)) == 666, "incomplete schedule set")
    scopes = {name: profile(name)[0].scope for name in PROFILES}
    failure_controls(out / "controls.sqlite", scopes)
    path = out / "reviews.sqlite"
    runs = run(path, schedules, scopes)
    profiles = recover(path, runs, schedules, scopes)
    for p in profiles.values():
        for r in p["runs"]:
            if r["writerFirst"]:
                final = p["states"][p["edges"][r["edges"][-1]][2]]
                require(final["receipt"] is None, "stale reviewer won")
    (out / "observations.json").write_bytes(encode(dict(sqlite=sqlite3.sqlite_version, profiles=profiles)))
    for name, p in profiles.items():
        print(name, len(p["runs"]), "episodes", len(p["edges"]), "distinct transitions")


if __name__ == "__main__":
    main()
