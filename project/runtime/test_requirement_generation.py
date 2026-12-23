"""Exercise the changes exported by Lean against the prior repaired stores."""
import argparse
from collections import Counter
from dataclasses import dataclass
from itertools import combinations
from pathlib import Path
import tempfile

import event_review
from records import encode, read, require, write
from test_requirement_discovery import Rows, Events, contexts
from test_transactional_review import create, perform, profile
from test_transaction_variants import INSERT, PUBLISH, Worker
from test_universal_repairs import checked, JOIN, PREDICATES, OVERWRITE
from transactional_review import connect

BACKUPS = ("revision", "pending", "receipt")
SCRIPTS = [s for n in range(len(BACKUPS)+1) for s in combinations(BACKUPS, n)]
WHERE = {"whereCurrent": JOIN, "wherePending": PREDICATES["pending"],
         "whereUnspent": PREDICATES["requireUnspent"], "whereUnapproved": PREDICATES["unapproved"]}


def omit(program, site):
    if site == "intact":
        return program
    if isinstance(program, dict):
        require(site in program["vetoes"], "unknown veto")
        return dict(program, vetoes=[v for v in program["vetoes"] if v != site])
    insert, update = program
    head, body = insert.split(" WHERE c.id=?")
    if site == "joinCurrent":
        head = head.replace(JOIN, "")
    elif site == "preserve":
        body = body.replace("DO NOTHING", OVERWRITE)
    else:
        body = body.replace(WHERE[site], "")
    result = [head+" WHERE c.id=?"+body, update]
    require(result != program, "guard was absent")
    return result


def reinforce(program, edits):
    """The secondary gate is outside the original sites, in the same transaction."""
    if isinstance(program, dict):
        return dict(program, backup=list(edits))
    guard = {"revision": "b.current=k.revision", "pending": "b.phase='pending'",
             "receipt": "NOT EXISTS (SELECT 1 FROM tx_receipt z WHERE z.id=b.id)"}
    extra = " AND EXISTS (SELECT 1 FROM tx_case b WHERE b.id=c.id AND " + \
            " AND ".join(guard[e] for e in edits)+")" if edits else ""
    return [program[0].replace(" ON CONFLICT", extra+" ON CONFLICT"), program[1]]


@dataclass(frozen=True)
class CheckedPolicy(event_review.Policy):
    backup: tuple

    def accepts(self, epoch, ticket, phase, spent):
        tests = dict(revision=ticket == epoch, pending=phase == "pending", receipt=not spent)
        return super().accepts(epoch, ticket, phase, spent) and all(tests[e] for e in self.backup)


def prefixes():
    yield ["bob.read"], None
    yield ["bob.read", "republish"], None
    yield ["alice.read", "alice.commit", "reconsider", "bob.read"], None
    for grant, path in contexts().items():
        yield path+["inspect"], grant


def exercise(store, name, path, grant):
    create(store, name)
    tokens = {}
    for op in path:
        if op == "inspect":
            tokens["bob"] = store.inspect("bob", grant)
            require(tokens["bob"] is not None, "inspection unavailable")
        elif op == "reconsider":
            require(store.reconsider(0), "reconsideration unavailable")
        else:
            require(perform(store, name, op, tokens), "prefix call refused")
    before = store.snapshot()
    issued = before["copies"]["bob"]
    accepted = store.commit("bob", tokens["bob"])
    after = store.snapshot()
    return dict(path=path, grant=grant, issued=issued, epoch=before["revision"],
                phase=before["phase"], spent=before["receipt"] is not None,
                accepted=accepted, receipt=after["receipt"], finalPhase=after["phase"])


def measurements(name, rows, log, cache):
    scope = profile(name)[0].scope

    def measure(src, edits):
        program = reinforce(src, edits)
        key = encode(program)
        if key not in cache:
            observations = []
            for j, (path, grant) in enumerate(prefixes()):
                episode = f"guard-{len(cache)}-{j}"
                if isinstance(src, list):
                    store = Rows(Worker(rows, {INSERT: program[0], PUBLISH: program[1]}), scope, episode)
                else:
                    policy = CheckedPolicy(tuple(src["vetoes"]), src["immediate"], edits)
                    store = Events(log, scope, episode, policy)
                observations.append(exercise(store, name, path, grant))
            cache[key] = observations
        return cache[key]

    return measure


def benchmark(name, old, proposals, folder):
    cache, results, refs = {}, {}, []
    with connect(folder / "rows.sqlite", initialize=True) as rows, \
            event_review.connect(folder / "events.sqlite", initialize=True) as log:
        measure = measurements(name, rows, log, cache)
        for c, proposal in zip(old["cases"], proposals, strict=True):
            require(c["id"] == proposal["source"], "prior source mismatch")
            idx = c["patch"]["target"]
            refs.append(idx)
            if idx in results:
                require(results[idx]["proposal"]["requirements"] == proposal["requirements"], "alias mismatch")
                continue
            src = old["programs"][idx]["program"]
            baseline = measure(src, ())
            rows_found = []
            for site in ["intact"] + proposal["requirements"]:
                exposed = omit(src, site)
                observed = measure(exposed, ())
                mismatches = [i for i, (x,y) in enumerate(zip(baseline, observed, strict=True)) if x != y]
                failure = None
                if mismatches:
                    i = mismatches[0]
                    require(not baseline[i]["accepted"] and observed[i]["accepted"], "unexpected response")
                    failure = observed[i]
                def covers(edits):
                    return all(any(dict(revision=t["issued"] != t["epoch"], pending=t["phase"] != "pending",
                                        receipt=t["spent"])[e] for e in edits)
                               for t in (observed[i] for i in mismatches))
                fixes = [s for s in SCRIPTS if covers(s)]
                require(fixes and len(fixes[0]) <= 1, "no atomic backup")
                fix = fixes[0]
                require(measure(exposed, fix) == baseline, "individual replay disagreement")
                rows_found.append(dict(site=site, witness=failure, backup=fix[0] if fix else None))
            patch = next(es for es in SCRIPTS if all(
                r["backup"] is None or r["backup"] in es for r in rows_found))
            for r in rows_found:
                require(measure(omit(src, r["site"]), patch) == baseline, "combined replay disagreement")
            results[idx] = dict(id=idx, proposal=proposal, checks=rows_found, patch=patch,
                                replacement=reinforce(src, patch))
    return dict(profile=name, references=refs, executions=len(cache)*len(list(prefixes())),
                programs=list(results.values()))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("discovery", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    proposals = read(args.output / "requirements.json")
    for name in ("research", "prior-use"):
        previous = checked(args.discovery, name+".json")
        require(previous["profile"] == name, "wrong domain")
        with tempfile.TemporaryDirectory() as folder:
            data = benchmark(name, previous, proposals[name], Path(folder))
        write(args.output / (name+".json"), data)
        print(name, len(data["programs"]), data["executions"],
              Counter(r["backup"] for c in data["programs"] for r in c["checks"] if r["site"] != "intact"))


if __name__ == "__main__":
    main()
