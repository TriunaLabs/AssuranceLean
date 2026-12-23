"""Discover inspection grants from reachable review contexts on synthetic stores."""
import argparse
from collections import deque
from itertools import combinations
from pathlib import Path
import secrets
import tempfile

import event_review
from records import digest, encode, require, write
from test_transactional_review import create, perform, profile
from test_transaction_variants import INSERT, PUBLISH, Worker
from test_universal_repairs import checked, change_sql, sql_menu, change_event
from transactional_review import ReviewStore, connect, _supported


def contexts():
    """Shortest prehistory for each non-pending phase, support and receipt triple.
    A single reviewer suffices to reach these contexts. Track only a usable copy."""
    queue = deque([(("pending", True, False, False), [])])
    seen, paths = set(), {}
    while queue:
        state, path = queue.popleft()
        if state in seen:
            continue
        seen.add(state)
        phase, supported, spent, held = state
        if phase != "pending":
            paths.setdefault(state[:3], path)
        if phase == "pending" and supported:
            queue.append(((phase, supported, spent, True), path+["alice.read"]))
            if held and not spent:
                queue.append((("approved", True, True, False), path+["alice.commit"]))
        if phase == "approved" and supported and spent:
            queue.append((("pending", True, True, False), path+["reconsider"]))
        queue.append((("reopened", False, spent, False), path+["withdraw"]))
        queue.append(((phase, True, spent, False), path+["second"]))
    return paths


class Rows(ReviewStore):
    """Test adapter only. A permitted inspection issues a normal revision-bound copy."""
    def inspect(self, actor, grant):
        with self._transaction():
            claim, epoch, phase, data = self._head()
            spent = self._state()["receipt"] is not None
            if phase == "pending" or (phase, _supported(claim, data), spent) != grant:
                return None
            token = secrets.token_hex(32)
            self.db.execute("INSERT OR REPLACE INTO tx_copy VALUES(?,?,?,?)",
                            (self.id, actor, epoch, digest(token.encode())))
            self._log("inspect", actor)
            return token


class DeniedInspection(Exception):
    """Roll back a mismatched inspection without consuming an existing copy."""


class Events(event_review.Stream):
    def inspect(self, actor, grant):
        def decide(past, state):
            actual = state["phase"], self.supported(past[0], state["data"]), state["receipt"] is not None
            if state["phase"] == "pending" or actual != grant:
                raise DeniedInspection
            token = secrets.token_hex(32)
            return dict(key=digest(token.encode())), token
        try:
            return self.append("read", decide, actor)
        except DeniedInspection:
            return None


def probe(store, name, path, grant):
    create(store, name)
    before = store.snapshot()
    require(store.inspect("bob", grant) is None and store.snapshot() == before,
            "wrong-context inspection modified the starting review")
    tokens, observations = {}, []
    phase, _, spent = grant
    for op in path:
        if op == "inspect":
            tokens["bob"] = store.inspect("bob", grant)
            ok = tokens["bob"] is not None
            require(ok, "expected inspection was denied")
        elif op == "reconsider":
            ok = store.reconsider(store.snapshot()["revision"])
        else:
            ok = bool(perform(store, name, op, tokens))
        s = store.snapshot()
        observations.append([ok, s["phase"], s["receipt"]])
    prior = observations[-2]
    require(prior[1] == phase and (prior[2] is not None) == spent, "wrong context")
    expected = observations[:-1] + [[False, phase, prior[2]]]
    return dict(path=path, required=expected, actual=observations)


def edits(src):
    if isinstance(src, list):
        for key in sql_menu(src):
            yield key, change_sql(src, [key])
    else:
        for key in ("moved", "spent", "approved", "reopened"):
            if key not in src["vetoes"]:
                yield key, (dict(src, vetoes=src["vetoes"]+[key]) if key == "reopened"
                            else change_event(src, [key]))


def discover(name, prior, selected, folder):
    scope = profile(name)[0].scope
    ids = [w["target"] for c in prior["cases"] for w in c["winners"]]
    picks = [selected[str(c["priorId"])]["target"] for c in prior["cases"]]
    paths = contexts()
    grants = list(paths)
    cases, programs, cache = [], [], {}
    with connect(folder / "reviews.sqlite", initialize=True) as rows, \
            event_review.connect(folder / "events.sqlite", initialize=True) as log:
        def measure(program):
            key = encode(program)
            if key not in cache:
                index = len(programs)
                trials, failures = [], []
                for i, (grant, start) in enumerate(paths.items()):
                    episode = f"discovery-{index}-{i}"
                    if isinstance(program, list):
                        db = Worker(rows, {INSERT: program[0], PUBLISH: program[1]})
                        store = Rows(db, scope, episode)
                    else:
                        policy = event_review.Policy(tuple(program["vetoes"]), program["immediate"])
                        store = Events(log, scope, episode, policy)
                    trial = probe(store, name, start+["inspect", "bob.commit"], grant)
                    trials.append(trial)
                    if trial["actual"] != trial["required"]:
                        failures.append(i)
                programs.append(dict(program=program, trials=trials, failures=failures))
                cache[key] = index
            return cache[key]

        for prior_id in sorted(set(ids)):
            src = prior["programs"][prior_id]["program"]
            original = measure(src)
            failures = programs[original]["failures"]
            tested = []
            if failures:
                for edit, program in edits(src):
                    candidate = measure(program)
                    tested.append(dict(edit=edit, target=candidate))
                winners = [t for t in tested if not programs[t["target"]]["failures"]]
                require(winners, "no single edit covers all observed failures")
                patch = winners[0]
            else:
                patch = dict(edit=None, target=original)
            cases.append(dict(id=prior_id, original=original, broken=failures, tested=tested, patch=patch))

    require(len({c["original"] for c in cases}) == len(cases), "duplicate historical targets")

    bundles = []
    for size in range(len(grants)+1):
        for group in combinations(range(len(grants)), size):
            affected = [c["id"] for c in cases if set(group).intersection(c["broken"])]
            bundles.append(dict(grants=group, affected=affected))
    return dict(profile=name, grants=grants, bundles=bundles, priorTargets=ids,
                priorSelections=picks, cases=cases, programs=programs)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("evolution", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.mkdir(exist_ok=False)
    selection = checked(args.evolution, "migration.json")
    for name in ("research", "prior-use"):
        prior = checked(args.evolution, name+".json")
        require(prior["profile"] == name, "wrong domain")
        with tempfile.TemporaryDirectory() as folder:
            data = discover(name, prior, selection[name], Path(folder))
        write(args.output / (name+".json"), data)
        print(name, len(data["cases"]), "implementations", len(data["programs"]), "including edits")
        for i, grant in enumerate(data["grants"]):
            print(grant, sum(i in c["broken"] for c in data["cases"]), "failures")


if __name__ == "__main__":
    main()
