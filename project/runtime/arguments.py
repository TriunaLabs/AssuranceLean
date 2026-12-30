"""Versioned, scoped evidence arguments for the existing Ledger and Monitor."""
from dataclasses import asdict, dataclass
import json
import os
import subprocess
from types import MappingProxyType

from documents import label, nat
from records import digest, encode, require
from revalidation import GATE, Pin, Policy


def revision(name):
    label(name)
    base, _, number = name.rpartition("@")
    require(base and "@" not in base and number.isascii() and number.isdigit()
            and not number.startswith("0"), "expected stable ID and positive revision")
    nat(int(number))
    return base, int(number)


@dataclass(frozen=True)
class Argument:
    name: str
    premises: tuple = ()
    parents: tuple = ()
    guards: tuple = ()


@dataclass(frozen=True)
class Claim:
    name: str
    statement: str
    arguments: tuple
    mapping: Pin
    coverage: Pin
    review: Pin
    defeaters: tuple = ()
    mentions: tuple = ()


def unique(items, kind):
    require(type(items) is tuple and len(items) <= 64 and all(type(x) is kind for x in items)
            and len(set(items)) == len(items), "expected bounded immutable distinct inputs")


def pins(c):
    yield c.mapping
    yield c.coverage
    yield c.review
    yield from c.defeaters
    for a in c.arguments:
        yield from a.premises
        yield from a.guards


def wire(c):
    return dict(name=c.name, mapping=c.mapping.wire(), coverage=c.coverage.wire(),
                review=c.review.wire(), defeaters=[p.wire() for p in c.defeaters],
                arguments=[dict(name=a.name, parents=a.parents, premises=[p.wire() for p in a.premises],
                                guards=[p.wire() for p in a.guards]) for a in c.arguments])


class ArgumentPolicy(Policy):
    """The trusted host supplies a closed manifest. Lean alone determines readiness."""
    gate = GATE.with_name("argument_review.exe" if os.name == "nt" else "argument_review")

    def __init__(self, scope, claims, *, producer, purpose, sensitivity, recorded, observers=()):
        self.scope = scope
        for value in (producer, purpose, sensitivity, *observers):
            label(value)
        nat(recorded)
        self.observers = frozenset(observers)
        unique(claims, Claim)
        self.rules = MappingProxyType({c.name: c for c in claims})
        require(claims and len(self.rules) == len(claims), "empty or duplicate claim revision")
        self.direct, self.parents, self.slots = {}, {}, {}
        objects = {}
        for c in sorted(claims, key=lambda x: x.name):
            revision(c.name)
            label(c.statement)
            unique(c.arguments, Argument)
            unique(c.mentions, str)
            unique(c.defeaters, Pin)
            require(c.arguments and all(k in self.rules for k in c.mentions), "missing routes or unknown mention")
            require(len({c.mapping, c.coverage, c.review}) == 3, "distinct control evidence required")
            self._register(objects, c.name, "claim", asdict(c))
            for a in c.arguments:
                unique(a.premises, Pin)
                unique(a.parents, str)
                unique(a.guards, Pin)
                require(a.premises or a.parents, "vacuous route")
                self._register(objects, a.name, "argument", dict(conclusion=c.name, **asdict(a)))
                for parent in a.parents:
                    require(parent in self.rules, "unknown parent revision")
                    self.parents.setdefault(parent, set()).add(c.name)
            for p in pins(c):
                require(type(p) is Pin and p.scope == scope, "wrong evidence scope")
                require(self.slots.setdefault(p.slot, p) == p, "conflicting pinned revision")
                self.direct.setdefault(p, set()).add(c.name)
        for obj in objects.values():
            if obj["previous"]:
                prior = objects.get(obj["previous"])
                require(prior and prior["kind"] == obj["kind"], "missing prior revision")
        for index in (self.direct, self.parents):
            for key in index:
                index[key] = frozenset(index[key])
        for attr in ("direct", "parents", "slots"):
            object.__setattr__(self, attr, MappingProxyType(getattr(self, attr)))
        self.manifest = encode(dict(schema="evidence-arguments/1", encoder="records/1",
                                    scope=asdict(scope), producer=producer, purpose=purpose,
                                    sensitivity=sensitivity, recorded=recorded, observers=sorted(self.observers),
                                    objects=objects))
        require(len(self.manifest) <= 1_048_576, "oversize argument manifest")
        self.sha256 = digest(self.manifest)
        self.purpose = purpose

    def __setattr__(self, name, value):
        if hasattr(self, name):
            raise AttributeError("immutable argument policy")
        super().__setattr__(name, value)

    def _register(self, objects, name, kind, body):
        stable, version = revision(name)
        require(name not in objects, "duplicate object revision")
        objects[name] = dict(kind=kind, stable=stable, revision=version, body=body,
                             previous=f"{stable}@{version - 1}" if version > 1 else None,
                             digest=digest(encode(body)))

    def dependencies(self, name):
        pending, seen = [name], set()
        while pending:
            key = pending.pop()
            if key not in seen:
                seen.add(key)
                pending.extend(k for a in self.rules[key].arguments for k in a.parents)
        return sorted(seen)

    def evaluate(self, events, cutoff, tick, names):
        # Include the complete positive dependency closure, even for selective replay.
        deps = {n: self.dependencies(n) for n in names}
        graph = [self.rules[k] for k in sorted({k for keys in deps.values() for k in keys})]
        inputs = list(dict.fromkeys(p for c in graph for p in pins(c)))
        records = {p: [] for p in inputs}
        facts = []
        for e in events:
            if e["seq"] > cutoff:
                continue
            item = e["pin"]
            pin = self.slots.get((item["predicate"], item["source"], item["revision"]))
            if pin in records and pin.wire() == item:
                records[pin].append(dict(seq=e["seq"], hash=e["hash"], role=e["role"], kind=e["kind"],
                                         start=e["start"], expiry=e.get("expiry")))
                facts.append(dict(pin=item, seq=e["seq"], kind=e["kind"], start=e["start"],
                                  expiry=e.get("expiry", 0)))
        targets = [c.name for c in graph]
        query = dict(facts=facts, atTime=tick, cutoff=cutoff, targets=targets,
                     claims=[wire(c) for c in graph], pins=[p.wire() for p in inputs])
        proc = subprocess.run([str(self.gate)], input=encode(query) + b"\n", check=True,
                              capture_output=True, timeout=60)
        out = json.loads(proc.stdout)
        states = dict(zip(inputs, out["states"], strict=True))
        results = {v["claim"]: v for v in out["claims"]}
        require(set(results) == set(targets), "missing or unexpected native verdict")
        for name in names:
            view = results[name]
            view["purpose"] = self.purpose
            view["formal"] = "conditional"
            view["theorem"] = "Assurance.Arguments.ready_grounded"
            view["activation"] = "active" if view["applicable"] else "dormant"
            view["work"] = "idle"
            view["groups"] = [
                dict(path=[name, key] if name != key else [name],
                     alternatives=[dict(pin=p.wire(), state=states[p], records=records[p])])
                for key in deps[name] for p in dict.fromkeys(pins(self.rules[key]))]
            # Pin positions alone include unused guards. Compare the active argument
            # revisions, including those supplying the parents of a live route.
            pending, active, visited = [name], set(), set()
            while pending:
                key = pending.pop()
                if key in visited:
                    continue
                visited.add(key)
                for a in self.rules[key].arguments:
                    if a.name in results[key]["routes"]:
                        active.add(a.name)
                        pending.extend(a.parents)
            view["groups"][0]["supportingArguments"] = sorted(active)
        return {n: results[n] for n in names}
