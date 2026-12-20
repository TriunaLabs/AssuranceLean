"""Shared finite search and evidence reporting. Domain adapters own semantics and invoke Lean."""
from dataclasses import dataclass
from itertools import combinations, permutations, product
from math import isfinite
from typing import Callable, Sequence


def require(condition, message):
    if not condition:
        raise ValueError(message)


def decision_maps(labels):
    """All total functions on a finite result alphabet, including the identity."""
    require(labels and len(set(labels)) == len(labels), "expected distinct outcomes")
    for values in product(labels, repeat=len(labels)):
        yield dict(zip(labels, values, strict=True))


def observation_key(value):
    """Preserve type distinctions such as a Boolean verdict versus a count of one."""
    if isinstance(value, dict):
        return (dict, frozenset((observation_key(k), observation_key(v)) for k, v in value.items()))
    if isinstance(value, (tuple, list)):
        return (type(value), tuple(map(observation_key, value)))
    if isinstance(value, float):
        require(isfinite(value), "nonfinite observation")
    return (type(value), value)


def guarded_candidates(labels, cases, outputs, features, atoms, violation, *, width=2):
    """Enumerate guarded substitutions. A screen can reject, never establish compliance.

    violation(case, features, old, new) returns the first violated requirement or None.
    Identical signatures are grouped only on these inputs, before proof checking.
    """
    require(cases and len(cases) == len(outputs) == len(features), "incomplete condition inputs")
    require(len(set(labels)) == len(labels) and set(outputs) <= set(labels), "invalid result alphabet")
    require(width >= 0 and len(atoms) == len(set(atoms)), "invalid guard grammar")
    require(all(type(row.get(key)) is bool for row in features for key in atoms), "missing Boolean feature")
    rejected, survivors, equivalent = [], [], []
    seen = {}
    for size in range(min(width, len(atoms)) + 1):
        for keys in combinations(atoms, size):
            for values in product([True, False], repeat=size):
                guard = dict(zip(keys, values, strict=True))
                active = [i for i, row in enumerate(features)
                          if all(row[k] == value for k, value in guard.items())]
                for old, new in permutations(labels, 2):
                    mapping = {d: new if d == old else d for d in labels}
                    spec = dict(guard=guard, mapping=mapping)
                    changes = tuple(i for i in active if outputs[i] == old)
                    for i in changes:
                        reason = violation(cases[i], features[i], old, new)
                        if reason is not None:
                            rejected.append(dict(**spec, obligation=reason, input=cases[i]))
                            break
                    else:
                        signature = (changes, new)
                        if not changes or signature in seen:
                            equivalent.append(dict(**spec, sameOnProbesAs=seen.get(signature, "baseline")))
                        else:
                            name = f"conditional-{len(survivors) + 1}"
                            seen[signature] = name
                            survivors.append(dict(**spec, name=name, changes=changes))
    return survivors, rejected, equivalent


@dataclass(frozen=True)
class Scope:
    """Each probe belongs to exactly one domain. Proofs come from the adapter's audited build."""
    name: str
    admits: Callable
    agreement: dict | None = None


def observation_diff(cases, left, right, certify):
    """Compare the adapter's declared observables, in its witness priority order."""
    require(cases and len(cases) == len(left) == len(right), "empty or incomplete comparison")
    differences = [dict(input=x, baseline=a, candidate=b) for x, a, b in zip(cases, left, right, strict=True)
                   if observation_key(a) != observation_key(b)]
    witness = None
    if differences:
        first = differences[0]
        before, after = certify(first["input"], first["baseline"], first["candidate"])
        require(before and after, "missing witness confirmation")
        witness = dict(**first, baselineTheorem=before, candidateTheorem=after)
    return dict(verdict="counterexample" if differences else "noWitnessWithinBound",
                probes=len(cases), differences=len(differences), witness=witness, disagreements=differences)


def checked_contract(proofs, names, allowed_axioms):
    """Validate an adapter's kernel-checked proof inventory. Never infer proofs from observations."""
    require(names and len(names) == len(set(names)), "empty or duplicate requirement")
    require([p["name"] for p in proofs] == list(names), "missing or reordered proof")
    for proof in proofs:
        digest = proof["statementSha256"]
        require(len(digest) == 64 and set(digest) <= set("0123456789abcdef"), "invalid statement digest")
        require(set(proof["axioms"]) <= allowed_axioms, "unexpected proof axiom")
    return tuple((p["name"], p["statementSha256"]) for p in proofs)


def assess(cases: Sequence, scopes: Sequence[Scope], baseline, candidates, certify, *,
           requirements, allowed_axioms, unresolved=()):
    """Assess checked implementations of one contract. No domain knowledge or proof inference.

    The caller supplies trusted builds with name, proofs and observations, and optional
    universal agreement certificates tied to a scope. Never use untrusted JSON as a build.
    A refuted requirement excludes an implementation. An unavailable check stays unresolved.
    """
    scopes, candidates, requirements = list(scopes), list(candidates), list(requirements)
    require(scopes and all(s.name for s in scopes) and len({s.name for s in scopes}) == len(scopes),
            "missing or duplicate scope")
    report = dict(schema="assurance.adequacy/1", requirements=list(requirements),
                  feasibleWitness=None, unresolved=list(unresolved), scopes={})
    if baseline is None:
        report["unresolved"].append("no checked implementation")
        report["scopes"] = {s.name: dict(status="unresolved") for s in scopes}
        return report
    contract = checked_contract(baseline["proofs"], requirements, allowed_axioms)
    report["feasibleWitness"] = baseline["name"]
    names = {baseline["name"]}
    require(len(baseline["observations"]) == len(cases), "incomplete baseline")
    for candidate in candidates:
        require(candidate["name"] not in names, "duplicate implementation")
        names.add(candidate["name"])
        require(checked_contract(candidate["proofs"], requirements, allowed_axioms) == contract,
                "candidate changed the specification")
        require(len(candidate["observations"]) == len(cases), "incomplete observations")
    partitions = {s.name: [] for s in scopes}
    for i, x in enumerate(cases):
        decisions = [(s.name, s.admits(x)) for s in scopes]
        require(all(type(ok) is bool for _, ok in decisions), "scope requires a Boolean decision")
        matches = [name for name, ok in decisions if ok]
        require(len(matches) == 1, "overlapping or unclassified probe")
        partitions[matches[0]].append(i)
    for s in scopes:
        indices = partitions[s.name]
        entry = dict(status="unresolved", probes=len(indices), comparisons=[])
        report["scopes"][s.name] = entry
        if not indices:
            entry["reason"] = "no applicable input"
            continue
        if s.agreement is not None:
            checked_contract([s.agreement], [s.agreement["name"]], allowed_axioms)
            entry["theorem"] = s.agreement
        subset = [cases[i] for i in indices]
        left = [baseline["observations"][i] for i in indices]
        for candidate in candidates:
            right = [candidate["observations"][i] for i in indices]
            result = observation_diff(subset, left, right, lambda *args: certify(candidate, *args))
            entry["comparisons"].append(dict(implementation=candidate["name"], **result))
        different = [v for v in entry["comparisons"] if v["differences"]]
        if different:
            require(s.agreement is None, "witness contradicts scoped agreement")
            entry["status"] = "checkedDisagreement"
            entry["selected"] = min(different, key=lambda v: v["differences"])["implementation"]
        elif s.agreement is not None:
            entry["status"] = "provedAgreement"
        elif candidates and not report["unresolved"]:
            entry["status"] = "boundedAgreement"
        else:
            entry["reason"] = "incomplete search or no checked alternative"
    return report
