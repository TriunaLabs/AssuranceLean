"""Signed resolution of reopened decisions over an existing scoped monitor history."""
from base64 import b64decode
import json
import os
import subprocess

from documents import fields, label, nat, validate_roots
from records import digest, encode, require, verified_with_signer
from revalidation import PROJECT

GATE = PROJECT / ".lake/build/bin" / ("resolve_review.exe" if os.name == "nt" else "resolve_review")
MEDIA = "application/vnd.assurance.review-resolution.v1+json"
SCHEMA = """
CREATE TABLE IF NOT EXISTS review_plan(
 scope TEXT PRIMARY KEY REFERENCES evidence_scope(scope), config TEXT NOT NULL);
CREATE TABLE IF NOT EXISTS review_closure(
 scope TEXT NOT NULL REFERENCES review_plan(scope), ordinal INTEGER NOT NULL,
 rule TEXT NOT NULL, opening INTEGER NOT NULL, packet BLOB NOT NULL, receipt BLOB NOT NULL,
 PRIMARY KEY(scope,ordinal), UNIQUE(scope,rule,opening));
"""


def fingerprint(value):
    return digest(encode(value))


def _parents(policy, rule):
    todo = list(policy.rules[rule].requires)
    seen = set()
    while todo:
        name = todo.pop()
        if name not in seen:
            seen.add(name)
            todo.extend(policy.rules[name].requires)
    return sorted(seen)


def _groups(pins, result, key):
    groups = []
    for i, group in enumerate(pins):
        options = []
        for j, pin in enumerate(group):
            state = result[key][i][j]
            if key == "remedy" and state == "missing" and result["observed"][i][j] == "supported":
                state = "predates-review"
            options.append(dict(pin=pin, state=state))
        groups.append(dict(met=result[key + "OK"][i], alternatives=options))
    return groups


class ReviewDesk:
    """Every case is identified by scope, decision revision and reopening batch."""

    @classmethod
    def from_graph(cls, ledger, reviewer, catalog=(), *, readonly=False):
        """Use a flat catalogue of possible observations without per-decision remedies."""
        from obligations import Derivation
        return cls(ledger, {}, reviewer, readonly=readonly, derivation=Derivation(ledger.policy, tuple(catalog)))

    def __init__(self, ledger, requirements, reviewer, *, readonly=False, derivation=None):
        self.ledger, self.db, self.scope = ledger, ledger.db, ledger.scope
        self.derivation = derivation
        require(derivation is None or not requirements, "choose one resolution policy")
        policy = ledger.policy
        # Validate the Ed25519 key format and separation from all four evidence roles.
        for role in ("ci", "service"):
            validate_roots({"keys": ledger.roots["keys"] | {role: reviewer}})
        self.roots = {"keys": {"reviewer": json.loads(encode(reviewer))}}
        self.parents = {rule: _parents(policy, rule) for rule in policy.rules}
        self.remedies = {}
        slots = dict(policy.slots)
        for rule, groups in requirements.items():
            require(rule in policy.rules and groups, "unknown or empty resolution rule")
            for group in groups:
                require(group and len(group) == len(set(group)), "invalid follow-up alternatives")
                for pin in group:
                    require(pin.scope == policy.scope and pin.predicate == group[0].predicate,
                            "wrong follow-up scope or predicate")
                    require(slots.setdefault(pin.slot, pin) == pin, "inconsistent follow-up revision")
            self.remedies[rule] = [[p.wire() for p in group] for group in groups]
        self.engine = digest(GATE.read_bytes())
        plan = self.remedies if derivation is None else derivation.config
        self.config = fingerprint([ledger.config, self.engine, self.roots, plan])
        self._cache = {}
        if not readonly:
            self.db.executescript(SCHEMA)
            with self.db:
                self.db.execute("INSERT OR IGNORE INTO review_plan VALUES(?,?)", (self.scope, self.config))
        row = self.db.execute("SELECT config FROM review_plan WHERE scope=?", (self.scope,)).fetchone()
        require(row == (self.config,), "resolution policy, reviewer or engine changed")

    def _verify(self, packet):
        body, signer = verified_with_signer(packet, self.roots, "reviewer", MEDIA)
        require(b64decode(packet["payload"]) == encode(body), "noncanonical resolution")
        fields(body, "proposal", "reason")
        label(body["reason"])
        require(body["reason"].strip(), "empty review reason")
        proposal = body["proposal"]
        fields(proposal, "scope", "config", "rule", "opening", "batch", "head", "assessment")
        require(proposal["scope"] == self.scope and proposal["config"] == self.config, "wrong review scope")
        label(proposal["rule"])
        nat(proposal["opening"])
        nat(proposal["batch"])
        return body, signer

    def _lean(self, queries):
        keys = {name: fingerprint(q) for name, q in queries.items()}
        missing = [n for n in queries if keys[n] not in self._cache]
        if missing:
            data = encode([queries[n] for n in missing]) + b"\n"
            proc = subprocess.run([str(GATE)], input=data, capture_output=True, timeout=60, check=True)
            for name, result in zip(missing, json.loads(proc.stdout), strict=True):
                self._cache[keys[name]] = result
        return {n: self._cache[key] for n, key in keys.items()}

    def _requirements(self, name, cases):
        if self.derivation is None:
            return self.remedies.get(name, [])
        return [d["options"] for d in cases[name]["duties"]]

    def _assess(self, batch, events, cases, names, approved=False):
        facts = [dict(pin=e["pin"], seq=e["seq"], kind=e["kind"], start=e["start"], expiry=e.get("expiry", 0))
                 for e in events[:batch["sequence"]]]
        queries, parents = {}, {}
        for name in names:
            parents[name] = {p: cases[p]["receipt"] for p in self.parents[name] if p in cases}
            queries[name] = dict(opened=cases[name]["sequence"], cutoff=batch["sequence"], atTime=batch["tick"],
                                 facts=facts, pending=[p for p, proof in parents[name].items() if proof is None],
                                 approved=approved, remedy=self._requirements(name, cases),
                                 original=[[p.wire() for p in group] for _, group in self.ledger.policy.paths[name]])
        reviews = {}
        for name, result in self._lean(queries).items():
            q = queries[name]
            base = _groups(q["original"], result, "original")
            for item, (path, _) in zip(base, self.ledger.policy.paths[name], strict=True):
                item["path"] = list(path)
            view = dict(original=base, followUp=_groups(q["remedy"], result, "remedy"),
                        prerequisites=parents[name], pending=q["pending"], eligible=result["eligible"],
                        configured=bool(q["remedy"]) and all(q["remedy"]), openedAt=cases[name]["tick"],
                        openedAfter=cases[name]["sequence"], cause=cases[name]["cause"])
            if self.derivation is not None:
                view["obligations"] = cases[name]["duties"]
            proposal = dict(scope=self.scope, config=self.config, rule=name, opening=cases[name]["opening"],
                            batch=batch["number"], head=fingerprint(batch), assessment=fingerprint(view))
            reviews[name] = dict(**view, proposal=proposal, closed=result["closed"])
            if result["closed"]:
                reviews[name]["witness"] = q
        return reviews

    def _step(self, batch, events, cases):
        # Closure support can lapse even when the original policy still passes.
        previous = cases.copy()
        lost = set(batch["reopened"])
        closed = [n for n, c in cases.items() if c["receipt"] is not None]
        reviewed = self._assess(batch, events, cases, closed)
        for name, view in reviewed.items():
            if not view["eligible"]:
                lost.add(name)
        lost.update({n for n in closed if any(p in lost for p in self.parents[n])})
        for name in sorted(lost):
            cases[name] = dict(opening=batch["number"], sequence=batch["sequence"], tick=batch["tick"],
                               cause=batch["causes"], receipt=None)
        if self.derivation is not None:
            self.derivation.update(batch, events, cases, previous, reviewed)

    def _accept(self, batch, events, cases, packet, tick, previous):
        body, signer = self._verify(packet)
        proposal = body["proposal"]
        name = proposal["rule"]
        require(name in cases and cases[name]["receipt"] is None, "review is not open")
        view = self._assess(batch, events, cases, [name], approved=True)[name]
        require(encode(proposal) == encode(view["proposal"]), "stale or altered review")
        require(view["closed"], "Lean rejected closure")
        nat(tick)
        require(batch["tick"] <= tick and (batch["nextDue"] is None or tick < batch["nextDue"]),
                "review outside checked interval")
        receipt = dict(previous=previous, tick=tick, engine=self.engine, reviewer=signer, packet=fingerprint(packet),
                       reason=body["reason"], review=view)
        cases[name]["receipt"] = fingerprint(receipt)
        return receipt

    def _replay(self, current=True):
        monitor = self.ledger.monitor
        last = monitor._latest()
        require(last is not None, "enable the monitor before review")
        events = self.ledger._events()
        if current:
            last = monitor._advance(last, events, monitor._now())
        require(last["sequence"] == len(events) and
                last["evidenceHead"] == (events[-1]["hash"] if events else self.ledger.config),
                "review journal mismatch")
        rows = self.db.execute("SELECT ordinal,rule,opening,packet,receipt FROM review_closure "
                               "WHERE scope=? ORDER BY ordinal", (self.scope,)).fetchall()
        cases, receipts = {}, []
        prior, previous = self.ledger.config, self.config
        for number, blob in self.db.execute("SELECT number,body FROM evidence_batch WHERE scope=? ORDER BY number",
                                            (self.scope,)):
            batch = json.loads(blob)
            require(batch["number"] == number and batch["previous"] == prior and number <= last["number"],
                    "invalid review history")
            prior = fingerprint(batch)
            self._step(batch, events, cases)
            while len(receipts) < len(rows):
                ordinal, rule, opening, packet, data = rows[len(receipts)]
                receipt = json.loads(data)
                proposal = receipt["review"]["proposal"]
                if proposal["batch"] != number:
                    break
                require(ordinal == len(receipts) and (rule, opening) == (proposal["rule"], proposal["opening"]),
                        "invalid resolution index")
                expected = self._accept(batch, events, cases, json.loads(packet), receipt["tick"], previous)
                require(encode(expected) == data, "resolution receipt differs")
                receipts.append(receipt)
                previous = fingerprint(receipt)
        require(prior == fingerprint(last) and len(receipts) == len(rows), "incomplete review history")
        return last, events, cases, receipts

    def queue(self):
        """Catch up deadlines, then derive all outstanding reviews, including ready but unsigned cases."""
        with self.db:
            self.db.execute("BEGIN IMMEDIATE")
            last, events, cases, _ = self._replay()
            return self._assess(last, events, cases, [n for n, c in cases.items() if c["receipt"] is None])

    def minimum_evidence(self, *, budget=4096, joint=True):
        """Compute all minimum evidence additions. This does not approve or close any review."""
        from minimum_evidence import minimum_evidence
        return minimum_evidence(self, budget=budget, joint=joint)

    def resolve(self, packet):
        body, _ = self._verify(packet)
        proposal = body["proposal"]
        with self.db:
            self.db.execute("BEGIN IMMEDIATE")
            last, events, cases, receipts = self._replay()
            for old in receipts:
                if old["packet"] == fingerprint(packet):
                    return old
            previous = fingerprint(receipts[-1]) if receipts else self.config
            receipt = self._accept(last, events, cases, packet, self.ledger.monitor._now(), previous)
            # A deadline crossed while the gate was running invalidates the prepared write.
            end = self.ledger.monitor._now()
            require(receipt["tick"] <= end and (last["nextDue"] is None or end < last["nextDue"]),
                    "deadline crossed during review")
            self.db.execute("INSERT INTO review_closure VALUES(?,?,?,?,?,?)",
                            (self.scope, len(receipts), proposal["rule"], proposal["opening"],
                             encode(packet), encode(receipt)))
            return receipt

    def audit(self):
        """Check the full watch first, then reconstruct every signed closure without writing."""
        self.ledger.monitor.audit()
        with self.db:
            self.db.execute("BEGIN")
            last, events, cases, receipts = self._replay(current=False)
            pending = [n for n, c in cases.items() if c["receipt"] is None]
            return dict(config=self.config, receipts=receipts, open=self._assess(last, events, cases, pending))
