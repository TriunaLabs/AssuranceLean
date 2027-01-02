"""Project one explicitly selected AL-03 argument and its mandatory parent closure."""
from continuation import pin
from documents import nat, sha
from records import require


def route(policy, target, sources, events):
    """Refuse ambiguity and conditional routes. Never pick a convenient backup on restart."""
    selected = set(sources.values())
    needed, vetoes, visited = set(), set(), set()
    pending = [target]
    while pending:
        name = pending.pop()
        require(name not in visited, "cyclic or repeated route")
        visited.add(name)
        rule = policy.rules[name]
        positive = [a for a in rule.arguments if not a.guards]
        if len(positive) != 1:
            positive = [a for a in positive if any(pin(p.wire()) in selected for p in a.premises)]
        require(len(positive) == 1, "ambiguous evidence route")
        arg = positive[0]
        pending.extend(arg.parents)
        needed.update(pin(p.wire()) for p in (rule.mapping,rule.review,rule.coverage,*arg.premises))
        vetoes.update(pin(p.wire()) for p in rule.defeaters)
    require(selected and selected <= needed, "source outside selected argument")
    # An open collection can introduce a new defeater or mandatory parent. The original
    # continuation cannot silently acquire new obligations.
    predicates = {s.predicate for s in policy.selectors if s.target in visited}
    vetoes.update(pin(e["pin"]) for e in events if e["pin"]["predicate"] in predicates)
    return sorted(needed), sorted(vetoes)


def anchor_at(snapshot, now):
    stamp = snapshot["snapshot"]
    return dict(head=stamp["head"],sequence=snapshot["sequence"],generation=stamp["generation"],since=now)


def verify_anchor(anchor, events, stamp, accepted):
    """An unrelated append may extend the exact signed prefix. A fork cannot replace it."""
    sha(anchor["head"])
    for field in ("sequence","generation","since"):
        nat(anchor[field])
    seq = anchor["sequence"]
    require(0 < seq <= len(events) and events[seq-1]["hash"] == anchor["head"] and
            anchor["head"] == accepted["evidence"]["head"] and
            accepted["evidence"]["generation"] == anchor["generation"] <= stamp["generation"] and
            anchor["since"] >= accepted["tick"], "invalid recovery prefix")
