"""Expand declared collection reads at two cutoffs and route changes to consumers."""
from collections import deque
from dataclasses import asdict, dataclass, replace
import json
from types import MappingProxyType

from arguments import ArgumentPolicy, unique
from documents import label
from proof_impact import CHANGE
from records import digest, encode, require
from revalidation import decode_pin
from selective_monitor import SelectiveMonitor


@dataclass(frozen=True)
class Selector:
    """Any live member vetoes the target or adds a mandatory parent to every route."""
    target: str
    predicate: str
    parent: str | None = None


def paths(reverse, seeds):
    """Shortest deterministic explanation per seed set, including cycles and diamonds."""
    pending = deque((s,) for s in sorted(seeds))
    seen = {}
    while pending:
        path = pending.popleft()
        key = path[-1]
        if key not in seen:
            seen[key] = list(path)
            pending.extend((*path, n) for n in sorted(reverse.get(key, ())) if n not in seen)
    return seen


class SelectivePolicy(ArgumentPolicy):
    monitor_type = SelectiveMonitor

    def __init__(self, scope, claims, *, selectors, proofs=None, **options):
        super().__init__(scope, claims, **options)
        if proofs:
            proofs.check(self)
        self.proofs = proofs
        unique(selectors, Selector)
        for rule in selectors:
            label(rule.predicate)
            require(rule.target in self.rules and (rule.parent is None or rule.parent in self.rules),
                    "unknown selector endpoint")
        self.selectors = selectors
        self.options = MappingProxyType(dict(options, observers=tuple(sorted(self.observers))))
        self.predicates = frozenset(r.predicate for r in selectors)
        body = json.loads(self.manifest)
        body.update(selectiveVersion=1, selectors=[asdict(s) for s in selectors])
        body["proofReceipt"] = proofs.receipt if proofs else None
        object.__setattr__(self, "manifest", encode(body))
        object.__setattr__(self, "sha256", digest(self.manifest))

    def artifacts(self, events, tick):
        if not self.proofs:
            return None
        # A change notice is permanent once effective. Expiring it cannot restore an old proof.
        names = {e["pin"]["source"] for e in events if e["pin"]["predicate"] == CHANGE
                 and e["start"] <= tick}
        return self.proofs.plan(names)

    def expand(self, events, tick):
        # Only positive evidence and adverse events have bounded windows. Retirement
        # removes positive support, never an independently live challenge.
        positive, retired, disputed, unknown = set(), set(), set(), set()
        for e in events:
            p = decode_pin(e["pin"], self.scope)
            if self.proofs and p.predicate == CHANGE and p.source in self.proofs.nodes:
                continue
            if p.predicate not in self.predicates:
                if p not in self.direct:
                    unknown.add(e["seq"])
                continue
            if e["start"] > tick:
                continue
            if e["kind"] == "retire":
                retired.add(p)
            elif tick < e["expiry"]:
                (disputed if e["kind"] == "challenge" else positive).add(p)
        members = sorted((positive - retired) | disputed, key=lambda p: p.slot)
        rules = dict(self.rules)
        for read in self.selectors:
            match = tuple(p for p in members if p.predicate == read.predicate)
            if not match:
                continue
            c = rules[read.target]
            if read.parent is None:
                c = replace(c, defeaters=tuple(dict.fromkeys(c.defeaters + match)))
            else:
                c = replace(c, arguments=tuple(
                    replace(a, parents=tuple(dict.fromkeys(a.parents + (read.parent,))))
                    for a in c.arguments))
            rules[c.name] = c
        return ArgumentPolicy(self.scope, tuple(rules.values()), **self.options), sorted(unknown)

    def evaluate(self, events, cutoff, tick, names):
        prefix = events[:cutoff]
        policy, unknown = self.expand(prefix, tick)
        plan = self.artifacts(prefix, tick)
        views = policy.evaluate(prefix, cutoff, tick, names)
        for name, view in views.items():
            view["unknownSequences"] = unknown
            dependent = plan and self.proofs.target in policy.dependencies(name)
            if dependent:
                view["proofImpact"] = plan
            if unknown or (dependent and (plan["proofs"] or plan["counterexamples"] or plan["correspondence"])):
                view.update(ready=False, applicable=False, work="blocked", activation="dormant")
            view["bindings"] = digest(encode([asdict(policy.rules[k]) for k in policy.dependencies(name)]))
        return views

    def impact(self, prior, then, events, now, triggers):
        old, _ = self.expand(prior, then)
        new, _ = self.expand(events, now)
        reverse = {n: old.parents.get(n, frozenset()) | new.parents.get(n, frozenset()) for n in self.rules}
        causes = {}
        for e in triggers:
            p = decode_pin(e["pin"], self.scope)
            seeds = set(old.direct.get(p, ())) | set(new.direct.get(p, ()))
            seeds.update(r.target for r in self.selectors if r.predicate == p.predicate)
            if self.proofs and p.predicate == CHANGE and p.source in self.proofs.nodes:
                seeds.add(self.proofs.target)
            unknown = not seeds
            for name, path in paths(reverse, seeds or self.rules).items():
                causes.setdefault(name, []).append(dict(sequence=e["seq"], path=path, widened=unknown))
        return causes
