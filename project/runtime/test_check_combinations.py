"""Exhaustive omissions and minimum restorations on the two synthetic stores."""
import argparse
from itertools import combinations
from pathlib import Path
import tempfile

import event_review
from records import require, write
from test_requirement_generation import measurements, omit, prefixes, reinforce
from test_universal_repairs import checked
from transactional_review import connect


def subsets(items):
    for n in range(len(items)+1):
        yield from combinations(items, n)


def minimum_repairs(missing, failures):
    """Restoring sites leaves a smaller mask that has already been executed."""
    for cost in range(len(missing)+1):
        options = [list(es) for es in combinations(missing, cost)
                   if not failures[frozenset(missing).difference(es)]]
        if options:
            return options
    raise ValueError("the intact program fails")


def classify(src, original, backups, measure):
    labels = original + ["backup."+b for b in backups]
    require(len(labels) == len(set(labels)), "ambiguous check site")
    baseline = measure(src, ())
    failures, cuts, cases = {}, [], []
    for missing in subsets(labels):
        key = frozenset(missing)
        changed = src
        for site in original:
            if site in key:
                changed = omit(changed, site)
        retained = tuple(b for b in backups if "backup."+b not in key)
        observed = measure(changed, retained)
        violations = []
        for expected, actual in zip(baseline, observed, strict=True):
            if actual != expected:
                require(not expected["accepted"] and actual["accepted"], "unexpected difference")
                violations.append(actual)
        failures[key] = bool(violations)
        if violations and not any(set(c["missing"]) <= key for c in cuts):
            cuts.append(dict(missing=list(missing), witness=violations[0]))
        choices = minimum_repairs(missing, failures)
        cases.append(dict(missing=list(missing), failed=bool(violations), cost=len(choices[0]),
                          repairs=choices))
    require(not failures[frozenset()], "failed intact control")
    return dict(sites=labels, cuts=cuts, cases=cases)


def search(name, catalog, discovery, folder):
    cache, entries = {}, []
    with connect(folder / "rows.sqlite", initialize=True) as rows, \
            event_review.connect(folder / "events.sqlite", initialize=True) as log:
        # Temporary synthetic stores test transaction semantics, not crash recovery.
        for db in (rows, log):
            db.execute("PRAGMA synchronous=NORMAL")
        measure = measurements(name, rows, log, cache)
        for c in catalog["programs"]:
            idx = c["id"]
            src = discovery["programs"][idx]["program"]
            require(reinforce(src, c["patch"]) == c["replacement"], "changed starting program")
            original = [r["site"] for r in c["checks"] if r["site"] != "intact"]
            entries.append(dict(id=idx, original=classify(src, original, [], measure),
                                reinforced=classify(src, original, c["patch"], measure)))
    return dict(profile=name, executions=len(cache)*len(list(prefixes())), programs=entries)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("discovery", type=Path)
    parser.add_argument("generation", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.mkdir(exist_ok=False)
    for name in ("research", "prior-use"):
        catalog = checked(args.generation, name+".json")
        discovery = checked(args.discovery, name+".json")
        require(catalog["profile"] == discovery["profile"] == name, "wrong domain")
        with tempfile.TemporaryDirectory() as folder:
            data = search(name, catalog, discovery, Path(folder))
        write(args.output / (name+".json"), data)
        for mode in ("original", "reinforced"):
            groups = [p[mode] for p in data["programs"]]
            print(name, mode, data["executions"], "histories across both catalogs",
                  sum(len(g["cases"]) for g in groups), "masks",
                  sum(c["failed"] for g in groups for c in g["cases"]), "failures",
                  sum(len(g["cuts"]) for g in groups), "minimal sets")


if __name__ == "__main__":
    main()
