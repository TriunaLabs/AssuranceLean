"""Counterexample-guided repair of failed review SQL. Run only on synthetic stores."""
import argparse
import re
from contextlib import contextmanager
from itertools import combinations
from pathlib import Path
import tempfile

from records import digest, read, require, write
from structural_repairs import derive, render, schema
from test_transactional_review import PROFILES, decode, profile, recover, run
from test_transaction_variants import INSERT, PUBLISH, Worker, WRITER_PROGRAMS
from transactional_review import connect


def execute(pair, name, schedules, live):
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / "candidate.sqlite"

        @contextmanager
        def connection(target):
            require(path == target, "nonexperimental database")
            with connect(path) as db:
                yield Worker(db, dict(zip((INSERT, PUBLISH), pair)))

        scopes = {name: profile(name)[0].scope}
        episodes = run(path, schedules, scopes, connection=connection,
                       writers=WRITER_PROGRAMS, rounds=int(live))
        return recover(path, episodes, schedules, scopes)[name]


def trace(profile, i):
    edges = (profile["edges"][edge] for edge in profile["runs"][i]["edges"])
    return [(profile["states"][a], op, profile["states"][b]) for a, op, b in edges]


def controls(name, sources, failures):
    """Changing the bindings or the failed requirement must change the search."""
    tables = schema()
    for i in failures["exposed"]:
        sql = sources[i]
        v = failures["variants"][i]["violations"]
        stale = {k: w for k, w in v.items() if w[1] == "stale"}
        if not stale:
            continue
        renamed = re.sub(r"\bc\b", "head", re.sub(r"\bk\b", "ticket", sql["commit"]))
        args = renamed, sql["publish"], sql["profiles"][name]
        _, edits = derive(*args, stale, tables)
        require(any(e["sql"] == "head.current=ticket.revision" for e in edits),
                "predicate did not follow aliases")
        require(not derive(*args, {}, tables)[1], "edit without failed requirement")
        tables["tx_copy"]["references"].clear()
        try:
            derive(*args, stale, tables)
        except ValueError as error:
            require(str(error) == "unexplained failure", "unexpected schema failure")
            return
        raise ValueError("revision guard invented without a shared foreign key")
    raise ValueError("no stale receipt control")


def search(name, schedules, reference, sources, failures, directory):
    tables = schema()
    probes = list(failures["minimum"])
    trials, cases, cache = [], [], {}

    def evaluate(pair):
        if pair in cache:
            return cache[pair]
        index = len(trials)
        entry = dict(commit=pair[0], publish=pair[1])
        for full in (False, True):
            ids = list(range(len(schedules))) if full else list(probes)
            observed = execute(pair, name, [schedules[i] for i in ids], full)
            for i, sid in enumerate(ids):
                got, expected = trace(observed, i), trace(reference, sid)
                if got != expected:
                    step = next(k for k, (x, y) in enumerate(zip(got, expected), 1) if x != y)
                    entry["reject"] = dict(schedule=sid, step=step, trace=got)
                    if sid not in probes:
                        probes.append(sid)
                    break
            if "reject" in entry:
                break
            if full:
                entry["file"] = f"{name}-{index}.json"
                write(directory / entry["file"], observed)
        trials.append(entry)
        cache[pair] = index
        return index

    for src in failures["exposed"]:
        original = sources[src]
        parts, edits = derive(original["commit"], original["publish"], original["profiles"][name],
                              failures["variants"][src]["violations"], tables)
        tests, winners = [], []
        for cost in range(len(edits)+1):
            for subset in combinations(range(len(edits)), cost):
                pair = render(parts, [edits[i] for i in subset])
                index = evaluate(pair)
                tests.append(dict(edits=list(subset), trial=index))
                if "file" in trials[index]:
                    winners.append(list(subset))
            if winners:
                break
        require(winners, f"no repair for {name} SQL {src}")
        cases.append(dict(source=src, parts=parts, edits=edits, tests=tests, cost=cost, winners=winners))
        print(name, src, len(edits), "edits", len(tests), "subsets", len(winners), "minimum repairs", flush=True)
    return dict(probes=probes, trials=trials, cases=cases)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("variants", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--profile", choices=PROFILES)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=bool(args.profile))
    findings = read(args.variants / "findings.json")
    schedules = [tuple(map(decode, ops)) for ops in read(args.variants / "work.json")]
    require(len(schedules) == len(set(schedules)) == 696, "unexpected schedules")
    sources = {}
    for i, item in enumerate(findings["implementations"]):
        path = args.variants / f"sql-{i:02d}.json"
        require(item["id"] == i and digest(path.read_bytes()) == item["observationSha256"], "source changed")
        sources[i] = read(path)
    for name in ([args.profile] if args.profile else PROFILES):
        controls(name, sources, findings["profiles"][name])
        result = search(name, schedules, sources[0]["profiles"][name], sources,
                        findings["profiles"][name], args.output)
        write(args.output / f"{name}.json", result)


if __name__ == "__main__":
    main()
