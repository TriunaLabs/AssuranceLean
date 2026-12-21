"""Synthesize minimal edits and run the resulting SQL in fresh synthetic stores."""
import argparse
from collections import Counter
from dataclasses import asdict, replace
from itertools import combinations, product
from pathlib import Path

from records import digest, read, require, write
from test_transaction_variants import INSERT, PUBLISH, Plan, experiment
from test_transactional_review import PROFILES, decode, profile


FIELDS = ("revision", "pending", "preserve", "atomic")


def sql(plan):
    statements = plan.statements()
    return dict(plan=asdict(plan), commit=statements[INSERT], publish=statements[PUBLISH])


def catalog(directory, findings):
    plans = [Plan(*bits) for bits in product((True, False), repeat=len(FIELDS))]
    require(len(findings["implementations"]) == len(plans), "incomplete SQL family")
    for i, plan in enumerate(plans):
        path = directory / f"sql-{i:02d}.json"
        expected = sql(plan)
        require(findings["implementations"][i] ==
                dict(id=i, **expected, observationSha256=digest(path.read_bytes())), "SQL catalog mismatch")
        observed = read(path)
        require(all(observed[k] == value for k, value in expected.items()), "unexpected statement or plan")
    return {plan: i for i, plan in enumerate(plans)}


def search(plans, result):
    variants = result["variants"]
    require(len(variants) == len(plans), "incomplete profile")
    solutions, targets = [], {}
    for src, i in plans.items():
        v = variants[i]
        if not v["violations"] and not v["differences"]:
            continue
        # Prefer a witness from the minimum diagnostic suite.
        sid = next(k for k in result["minimum"] if str(k) in v["violations"])
        step, fault = v["violations"][str(sid)]
        rejected = []
        for cost in range(len(FIELDS) + 1):
            best, failed = [], []
            for edits in combinations(FIELDS, cost):
                updates = {k: not getattr(src, k) for k in edits}
                patched = replace(src, **updates)
                j = plans[patched]
                target = variants[j]
                if target["differences"] or target["violations"]:
                    failed.append(j)
                    continue
                best.append(dict(target=j, edits=list(edits)))
                targets[j] = patched
            if best:
                solutions.append(dict(source=i, cost=cost, witness=dict(schedule=sid, step=step, fault=fault),
                                      cheaperRejected=sorted(rejected),
                                      alternatives=sorted(best, key=lambda p: p["target"])))
                break
            rejected.extend(failed)
        else:
            raise ValueError(f"no repair in this family for SQL {i}")
    return solutions, targets


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("variants", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=False)
    findings = read(args.variants / "findings.json")
    plans = catalog(args.variants, findings)
    schedules = [tuple(map(decode, ops)) for ops in read(args.variants / "work.json")]
    require([list(ops) for ops in schedules] == findings["schedules"], "different workload")
    solutions, targets = {}, {}
    for name in PROFILES:
        solutions[name], chosen = search(plans, findings["profiles"][name])
        print(name, "minimum edit counts", sorted(Counter(s["cost"] for s in solutions[name]).items()))
        for j, plan in chosen.items():
            targets.setdefault(j, (plan, {}))[1][name] = profile(name)[0].scope
    # Each distinct resulting pair of statements runs once per relevant profile.
    # Multiple sources can produce exactly the same SQL.
    for j, (plan, scopes) in sorted(targets.items()):
        observed = experiment(plan, schedules, scopes)
        require(all(observed[k] == value for k, value in sql(plan).items()), "repair SQL mismatch")
        write(args.output / f"repaired-{j:02d}.json", observed)
    write(args.output / "repairs.json", dict(profiles=solutions,
          targets=[dict(id=j, **sql(plan)) for j, (plan, _) in sorted(targets.items())]))


if __name__ == "__main__":
    main()
