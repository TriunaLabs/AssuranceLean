"""Synthesize local repairs by replaying requirement failures on fresh synthetic stores."""
import argparse
from collections import Counter
from itertools import product
from pathlib import Path
import tempfile

import event_review
from records import digest, encode, read, require, write
from test_requirement_correctness import expected, observe
from test_transactional_review import PROFILES, profile
from test_transaction_variants import INSERT, PUBLISH, Worker
from test_universal_transfer import capped
from transactional_review import ReviewStore, connect

JOIN = " AND c.current=k.revision"
ZERO = " AND c.current=0"
LIMIT = " AND c.current<=2"
OVERWRITE = "DO UPDATE SET actor=excluded.actor,revision=excluded.revision"
DEFER = "UPDATE tx_case SET current=?1 WHERE id=?3"
ATOMIC = "UPDATE tx_case SET current=?1,phase=?2 WHERE id=?3"
PREDICATES = {"guardFilter": JOIN, "requireUnspent": " AND NOT EXISTS (SELECT 1 FROM tx_receipt r WHERE r.id=c.id)",
              "pending": " AND c.phase='pending'", "unapproved": " AND c.phase<>'approved'"}


def sql_menu(pair):
    insert, publish = pair
    head, where = insert.split(" WHERE c.id=?")
    return [name for name, enabled in [
        ("guardJoin", JOIN not in head), ("guardFilter", JOIN not in where),
        ("preserve", OVERWRITE in insert),
        *((k, v not in where) for k, v in PREDICATES.items() if k != "guardFilter"),
        ("atomic", publish == DEFER), ("dropInitial", ZERO in where),
        ("replaceInitial", ZERO in where and JOIN not in insert), ("dropCeiling", LIMIT in where)
    ] if enabled]


def change_sql(pair, edits):
    insert, publish = pair
    for e in edits:
        if e in PREDICATES:
            insert = insert.replace(" ON CONFLICT", PREDICATES[e]+" ON CONFLICT")
        elif e == "guardJoin":
            insert = insert.replace(" WHERE c.id=?", JOIN+" WHERE c.id=?")
        elif e == "preserve":
            insert = insert.replace(OVERWRITE, "DO NOTHING")
        elif e == "atomic":
            publish = ATOMIC
        elif e in ("dropInitial", "replaceInitial"):
            insert = insert.replace(ZERO, "" if e == "dropInitial" else JOIN)
        elif e == "dropCeiling":
            insert = insert.replace(LIMIT, "")
        else:
            raise ValueError(e)
    return [insert, publish]


def event_menu(p):
    v = p["vetoes"]
    return [name for name, enabled in [
        *((k, k not in v) for k in ("moved", "spent", "approved")),
        ("atomic", not p["immediate"]), ("dropLater", "later" in v),
        ("replaceLater", "later" in v and "moved" not in v)
    ] if enabled]


def change_event(p, edits):
    v = list(p["vetoes"])
    for e in edits:
        if e in ("moved", "spent", "approved"):
            v.append(e)
        elif e == "dropLater":
            v.remove("later")
        elif e == "replaceLater":
            v[v.index("later")] = "moved"
        elif e != "atomic":
            raise ValueError(e)
    return dict(vetoes=v, immediate=p["immediate"] or "atomic" in edits)


def scripts(menu):
    for bits in product((False, True), repeat=len(menu)):
        edits = [e for e, on in zip(menu, bits) if on]
        if not ({"dropInitial", "replaceInitial"} <= set(edits) or {"dropLater", "replaceLater"} <= set(edits)):
            yield edits


def search(source, measure):
    """A clean probe run only proposes a winner. Lean must prove it."""
    if isinstance(source, list):
        menu, apply = sql_menu(source), change_sql
    else:
        menu, apply = event_menu(source), change_event
    tested, winners = [], []
    for edits in sorted(scripts(menu), key=len):
        if winners and len(edits) > len(winners[0]["edits"]):
            break
        target, passes = measure(apply(source, edits))
        trial = dict(edits=edits, target=target)
        tested.append(trial)
        if passes:
            winners.append(trial)
    require(winners, "repair menu exhausted")
    return dict(source=source, menu=menu, cost=len(winners[0]["edits"]), tested=tested, winners=winners)


def synthesize(folder, name, sources, probes):
    scope = profile(name)[0].scope
    results, cache = [], {}
    with connect(folder / "rows.sqlite", initialize=True) as sql, \
            event_review.connect(folder / "events.sqlite", initialize=True) as log:
        def measure(program):
            key = encode(program)
            if key not in cache:
                idx = len(results)
                runs = []
                for j, path in enumerate(probes):
                    episode = f"repair-{idx}-{j}"
                    if isinstance(program, list):
                        db = Worker(sql, {INSERT: program[0], PUBLISH: program[1]})
                        store = ReviewStore(db, scope, episode)
                    else:
                        policy = event_review.Policy(tuple(program["vetoes"]), program["immediate"])
                        store = event_review.Stream(log, scope, episode, policy)
                    actual = observe(store, name, path)
                    runs.append(actual)
                    if actual != expected(path):
                        break
                cache[key] = (idx, actual == expected(path))
                results.append(dict(program=program, observations=runs))
            return cache[key]
        cases = {kind: [search(src, measure) for src in programs] for kind, programs in sources.items()}
    return dict(profile=name, expectedPair=PROFILES[name][0], cases=cases, programs=results)


def checked(directory, filename):
    path = directory / filename
    require(digest(path.read_bytes()) == read(directory / "validation.json")["sha256"][filename],
            "changed catalog or witnesses")
    return read(path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("semantic", type=Path)
    parser.add_argument("requirements", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.mkdir(exist_ok=False)
    catalog = checked(args.semantic, "manifest.json")["profiles"]
    failures = checked(args.requirements, "search.json")
    for name, other in [("research", "prior-use"), ("prior-use", "research")]:
        # The transfer catalog is indexed by destination, so SQL comes from
        # the opposite direction. Keep local trial and policy IDs intact.
        sources = dict(sql=[m["sql"] for m in catalog[other]["matches"]],
                       log=[o["program"] for o in catalog[name]["outputs"]],
                       control=[[capped(2), PUBLISH]])
        previous = failures[other]["trials"] + failures[name]["policies"] + [failures[other]["capped"]]
        probes = sorted({tuple(f["path"]) for f in previous if f}, key=lambda p: (len(p), p))
        require(probes, "empty witness pool")
        with tempfile.TemporaryDirectory() as folder:
            data = synthesize(Path(folder), name, sources, probes)
        data["probes"] = probes
        write(args.output / (name+".json"), data)
        for kind, cases in data["cases"].items():
            print(name, kind, Counter(c["cost"] for c in cases), "minimum repairs",
                  sum(len(c["winners"]) for c in cases if c["cost"]), "tested", sum(len(c["tested"]) for c in cases))


if __name__ == "__main__":
    main()
