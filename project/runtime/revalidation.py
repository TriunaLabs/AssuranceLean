"""Local evidence ledger. Authenticated journal in SQLite, applicability evaluated by Lean."""
from base64 import b64decode
from dataclasses import asdict, dataclass
import json
import os
from pathlib import Path
import subprocess

from automatic_revalidation import Monitor, WATCH_SCHEMA, support_mask
from evidence_wire import packet as parse_packet
from documents import fields, label, nat, sha, validate_roots
from records import digest, encode, require, verified_with_signer

PROJECT = Path(__file__).resolve().parents[1]
GATE = PROJECT / ".lake/build/bin" / ("revalidate.exe" if os.name == "nt" else "revalidate")
MEDIA = "application/vnd.assurance.evidence.{}.v1+json"
ROLES = {"support": "ci", "observe": "service", "challenge": "issuer", "retire": "authority"}
SCHEMA = """
CREATE TABLE IF NOT EXISTS evidence_scope(
 scope TEXT PRIMARY KEY, config TEXT NOT NULL);
CREATE TABLE IF NOT EXISTS evidence_manifest(
 scope TEXT PRIMARY KEY REFERENCES evidence_scope(scope), body BLOB NOT NULL);
CREATE TABLE IF NOT EXISTS evidence_quarantine(
 scope TEXT PRIMARY KEY REFERENCES evidence_scope(scope), seq INTEGER NOT NULL,
 head TEXT NOT NULL, reason TEXT NOT NULL, attempted TEXT NOT NULL);
CREATE TABLE IF NOT EXISTS evidence_event(
 scope TEXT NOT NULL REFERENCES evidence_scope(scope), seq INTEGER NOT NULL,
 token TEXT NOT NULL, packet BLOB NOT NULL, previous TEXT NOT NULL, hash TEXT NOT NULL,
 PRIMARY KEY(scope,seq), UNIQUE(scope,token));
CREATE TABLE IF NOT EXISTS evidence_receipt(
 scope TEXT NOT NULL REFERENCES evidence_scope(scope), token TEXT NOT NULL, request TEXT NOT NULL,
 receipt BLOB NOT NULL, hash TEXT NOT NULL, PRIMARY KEY(scope,token));
"""


@dataclass(frozen=True)
class Scope:
    workspace: str
    profile: str
    subject: str

    def __post_init__(self):
        for value in asdict(self).values():
            label(value)


@dataclass(frozen=True)
class Pin:
    scope: Scope
    predicate: str
    source: str
    revision: int
    artifact: str

    def __post_init__(self):
        label(self.predicate)
        label(self.source)
        nat(self.revision)
        require(self.revision > 0, "expected a positive revision")
        sha(self.artifact)

    def wire(self):
        return dict(**asdict(self.scope), predicate=self.predicate, source=self.source,
                    revision=self.revision, artifact=self.artifact)

    @property
    def slot(self):
        return self.predicate, self.source, self.revision


@dataclass(frozen=True)
class Rule:
    """Conjunction of groups and parent rules. Within a group pins are alternatives."""
    name: str
    groups: tuple = ()
    requires: tuple = ()
    mentions: tuple = ()


class Policy:
    def __init__(self, scope, rules, *, observers=()):
        self.scope = scope
        self.observers = frozenset(observers)
        self.rules = {r.name: r for r in rules}
        require(rules and len(self.rules) == len(rules), "empty policy or duplicate rule")
        self.direct, self.parents, self.paths = {}, {}, {}
        slots = {}
        for rule in rules:
            label(rule.name)
            name, _, version = rule.name.rpartition("@")
            require(name and version.isascii() and version.isdigit() and not version.startswith("0"),
                    "expected a versioned rule")
            require(rule.groups or rule.requires, "vacuous policy")
            require(len(set(rule.requires)) == len(rule.requires), "duplicate dependency")
            for name in rule.requires + rule.mentions:
                require(name in self.rules, "unknown rule")
            for parent in rule.requires:
                self.parents.setdefault(parent, set()).add(rule.name)
            for group in rule.groups:
                require(group and len(set(group)) == len(group), "empty or duplicate alternatives")
                for pin in group:
                    require(pin.scope == scope and pin.predicate == group[0].predicate, "wrong scope or predicate")
                    require(slots.setdefault(pin.slot, pin) == pin, "inconsistent revision digest")
                    self.direct.setdefault(pin, set()).add(rule.name)

        def expand(name, trail):
            require(name not in trail, "hard dependency cycle")
            if name not in self.paths:
                rule = self.rules[name]
                paths = [((name,), group) for group in rule.groups]
                for parent in rule.requires:
                    paths.extend(((name, *path), group) for path, group in expand(parent, trail | {name}))
                self.paths[name] = tuple(paths)
            return self.paths[name]

        for name in self.rules:
            expand(name, set())
        self.slots = slots
        self.sha256 = digest(encode([sorted(self.observers), [asdict(self.rules[k]) for k in sorted(self.rules)]]))

    def affected(self, pins):
        todo = [name for p in pins for name in self.direct.get(p, ())]
        seen = set()
        while todo:
            name = todo.pop()
            if name not in seen:
                seen.add(name)
                todo.extend(self.parents.get(name, ()))
        return sorted(seen)


def decode_pin(obj, scope):
    fields(obj, "workspace", "profile", "subject", "source", "predicate", "revision", "artifact")
    require(all(obj[k] == v for k, v in asdict(scope).items()), "wrong evidence scope")
    return Pin(scope, obj["predicate"], obj["source"], obj["revision"], obj["artifact"])


def authenticate(packet, roots, scope):
    action = next((k for k in ROLES if packet["payloadType"] == MEDIA.format(k)), None)
    require(action is not None, "unknown evidence type")
    body, signer = verified_with_signer(packet, roots, ROLES[action], MEDIA.format(action))
    kind = "support" if action == "observe" else action
    require(b64decode(packet["payload"]) == encode(body), "noncanonical evidence payload")
    extra = {"support": ("expiry", "observation"), "challenge": ("expiry", "reason"),
             "retire": ("replacement", "reason")}[kind]
    fields(body, "id", "pin", "start", *extra)
    label(body["id"])
    nat(body["start"])
    pin = decode_pin(body["pin"], scope)
    if kind != "retire":
        nat(body["expiry"])
        require(body["start"] < body["expiry"], "empty evidence interval")
    if kind == "support":
        label(body["observation"])
        require(pin.artifact == digest(body["observation"].encode()), "artifact digest mismatch")
    else:
        label(body["reason"])
    if kind == "retire":
        successor = decode_pin(body["replacement"], scope)
        require(successor.slot == (pin.predicate, pin.source, pin.revision + 1), "invalid successor")
    return dict(body, kind=kind, role=ROLES[action], signer=signer), pin


def _check_revision(policy, events, doc, pin):
    require(policy.slots.get(pin.slot, pin) == pin, "policy pins different bytes")
    source = None
    successor = None
    for event in events:
        other = decode_pin(event["pin"], policy.scope)
        require(other.slot != pin.slot or other == pin, "revision digest changed")
        if other == pin:
            if event["kind"] == "support":
                source = event
            if event["kind"] == "retire":
                require(doc["kind"] != "retire", "already superseded")
        if event["kind"] == "support" and event["pin"] == doc.get("replacement"):
            successor = event
        if event["kind"] == "retire" and event["pin"] == doc.get("replacement"):
            require(doc["start"] < event["start"], "successor already superseded")
        if doc["kind"] == "retire" and event.get("replacement") == doc["pin"]:
            require(event["start"] < doc["start"], "nonmonotone succession")
    if doc["kind"] == "support":
        require(source is None, "immutable evidence revision")
        require(doc["role"] == ("service" if pin.source in policy.observers else "ci"),
                "unauthorized source role")
    if doc["kind"] == "retire":
        require(source and successor, "replacement requires both signed revisions")
        require(source["start"] <= doc["start"] and successor["start"] <= doc["start"] < successor["expiry"],
                "replacement outside effective window")


def evaluate(policy, events, cutoff, tick, names):
    """The trusted host expands pinned hard edges. Lean decides each nonempty AND/OR policy."""
    if not names:
        return {}
    if hasattr(policy, "evaluate"):
        return policy.evaluate(events, cutoff, tick, names)
    facts = [dict(pin=e["pin"], seq=e["seq"], kind=e["kind"], start=e["start"], expiry=e.get("expiry", 0))
             for e in events]
    groups = [[[p.wire() for p in group] for _, group in policy.paths[name]] for name in names]
    query = dict(atTime=tick, cutoff=cutoff, facts=facts, policies=groups)
    proc = subprocess.run([str(GATE)], input=encode(query) + b"\n", capture_output=True, timeout=60, check=True)
    results = json.loads(proc.stdout)
    views = {}
    for name, result in zip(names, results, strict=True):
        reasons = []
        for (path, group), states in zip(policy.paths[name], result["states"], strict=True):
            alternatives = []
            for pin, state in zip(group, states, strict=True):
                records = [e for e in events if e["pin"] == pin.wire() and e["seq"] <= cutoff]
                alternatives.append(dict(pin=pin.wire(), state=state, records=records))
            reasons.append(dict(path=list(path), alternatives=alternatives))
        views[name] = dict(ready=result["ready"], groups=reasons)
    return views


class Ledger:
    """One scoped view of a local database. Bind the scope to a fixed trust and policy manifest."""
    def __init__(self, db, policy, roots, *, readonly=False, clock=None, clock_id=None):
        validate_roots(roots)
        self.db, self.policy = db, policy
        self.roots = json.loads(encode(roots))
        self.scope = digest(encode(asdict(policy.scope)))
        self.engine = digest(getattr(policy, "gate", GATE).read_bytes())
        self.manifest = getattr(policy, "manifest", None)
        self.config = digest(encode([policy.sha256, self.roots, self.engine]))
        db.execute("PRAGMA foreign_keys=ON")
        if not readonly:
            monitor_type = getattr(policy, "monitor_type", Monitor)
            db.executescript(SCHEMA + WATCH_SCHEMA + getattr(monitor_type, "schema", ""))
            with db:
                created = db.execute("INSERT OR IGNORE INTO evidence_scope VALUES(?,?)", (self.scope, self.config))
                if created.rowcount and self.manifest is not None:
                    db.execute("INSERT INTO evidence_manifest VALUES(?,?)", (self.scope, self.manifest))
        row = db.execute("SELECT config FROM evidence_scope WHERE scope=?", (self.scope,)).fetchone()
        require(row == (self.config,), "trust, policy or engine changed")
        self.monitor = getattr(policy, "monitor_type", Monitor)(self, clock, clock_id)

    def quarantine(self):
        if self.manifest is None:
            return None
        row = self.db.execute("SELECT seq,head,reason,attempted FROM evidence_quarantine WHERE scope=?",
                              (self.scope,)).fetchone()
        return dict(zip(("sequence", "head", "reason", "attempted"), row)) if row else None

    def check_scope(self):
        require(self.quarantine() is None, "scope quarantined")

    def _events(self, *, historical=False):
        if self.manifest is not None:
            if not historical:
                self.check_scope()
            row = self.db.execute("SELECT body FROM evidence_manifest WHERE scope=?", (self.scope,)).fetchone()
            require(row == (self.manifest,), "missing or altered argument manifest")
        events = []
        prior = self.config
        rows = self.db.execute("SELECT seq,token,packet,previous,hash FROM evidence_event WHERE scope=? ORDER BY seq",
                               (self.scope,))
        for seq, token, blob, previous, fingerprint in rows:
            packet = parse_packet(blob) if self.manifest is not None else json.loads(blob)
            doc, pin = authenticate(packet, self.roots, self.policy.scope)
            require(seq == len(events) + 1 and token == doc["id"] and previous == prior and
                    fingerprint == digest(encode([prior, seq, packet])), "journal integrity failure")
            _check_revision(self.policy, events, doc, pin)
            events.append(dict(doc, seq=seq, hash=fingerprint))
            prior = fingerprint
        return events

    def snapshot(self, tick, cutoff=None):
        nat(tick)
        events = self._events()
        if cutoff is None:
            cutoff = len(events)
        nat(cutoff)
        require(cutoff <= len(events), "unknown sequence")
        return self._evaluate(events[:cutoff], tick, sorted(self.policy.rules))

    def _evaluate(self, events, tick, names):
        return evaluate(self.policy, events, len(events), tick, names)

    def _affected(self, records):
        return self.policy.affected({decode_pin(e["pin"], self.policy.scope) for e in records})

    def checkpoint(self):
        events = self._events()
        return dict(scope=self.scope, sequence=len(events), head=events[-1]["hash"] if events else self.config)

    def ingest(self, raw):
        """The bytes entry point checks the outer envelope before JSON can discard duplicate keys."""
        return self.append(parse_packet(raw))

    def _collision(self, events, prior, packet, doc, pin):
        if doc["kind"] == "support":
            require(doc["role"] == ("service" if pin.source in self.policy.observers else "ci"),
                    "unauthorized source role")
        if prior and prior[1] != encode(packet):
            return "conflicting event identity"
        if self.policy.slots.get(pin.slot, pin) != pin:
            return "pinned revision conflict"
        for event in events:
            other = decode_pin(event["pin"], self.policy.scope)
            if other.slot == pin.slot and other != pin:
                return "revision digest conflict"
            if (other == pin and event["kind"] == doc["kind"] == "support"
                    and any(event[k] != doc[k] for k in ("start", "expiry"))):
                return "revision interval conflict"
        return None

    def append(self, packet, *, expected_head=None):
        if self.manifest is not None:
            packet = parse_packet(encode(packet))
        doc, pin = authenticate(packet, self.roots, self.policy.scope)
        with self.db:
            self.db.execute("BEGIN IMMEDIATE")
            events = self._events()
            if expected_head is not None:
                require(expected_head == (events[-1]["hash"] if events else self.config), "STALE_SNAPSHOT")
            existing = self.db.execute("SELECT seq,packet FROM evidence_event WHERE scope=? AND token=?",
                                       (self.scope, doc["id"])).fetchone()
            if self.manifest is not None:
                reason = self._collision(events, existing, packet, doc, pin)
                if reason:
                    head = events[-1]["hash"] if events else self.config
                    self.db.execute("INSERT INTO evidence_quarantine VALUES(?,?,?,?,?)",
                                    (self.scope, len(events), head, reason, digest(encode(packet))))
                    # A rejected packet must leave the fence durable after the caller sees the error.
                    self.db.commit()
                    raise ValueError("scope quarantined: " + reason)
            if existing:
                require(existing[1] == encode(packet), "conflicting idempotency key")
                return existing[0]
            _check_revision(self.policy, events, doc, pin)
            seq = len(events) + 1
            previous = events[-1]["hash"] if events else self.config
            fingerprint = digest(encode([previous, seq, packet]))
            self.db.execute("INSERT INTO evidence_event VALUES(?,?,?,?,?,?)",
                            (self.scope, seq, doc["id"], encode(packet), previous, fingerprint))
            self.monitor.on_append(events, dict(doc, seq=seq, hash=fingerprint))
            return seq

    def changes(self, before, after):
        """Recompute only descendants of new evidence and crossed time boundaries."""
        events = self._events()
        old, then = before
        new, now = after
        for value in (*before, *after):
            nat(value)
        require(old <= new <= len(events) and then <= now, "invalid replay interval")
        changed = [e for e in events[:new] if e["seq"] > old or
                   then < e["start"] <= now or then < e.get("expiry", 0) <= now]
        if hasattr(self.policy, "impact"):
            names = sorted(self.policy.impact(events[:old], then, events[:new], now, changed))
        else:
            names = self._affected(changed)
        left = evaluate(self.policy, events, old, then, names)
        right = evaluate(self.policy, events, new, now, names)
        return dict(rechecked=names, reopened=[n for n in names if left[n]["ready"] and not right[n]["ready"]],
                    restored=[n for n in names if not left[n]["ready"] and right[n]["ready"]],
                    rebound=[n for n in names if left[n]["ready"] and right[n]["ready"] and
                             support_mask(left[n]["groups"]) != support_mask(right[n]["groups"])],
                    current=right)

    def _receipt(self, name, tick, events):
        nat(tick)
        require(name in self.policy.rules, "unknown decision")
        result = evaluate(self.policy, events, len(events), tick, [name])[name]
        return dict(scope=asdict(self.policy.scope), policy=self.policy.sha256, engine=self.engine,
                    rule=name, tick=tick, sequence=len(events), head=events[-1]["hash"] if events else self.config,
                    result=result)

    def inspect(self, name, tick):
        events = self._events()
        ticket = self._receipt(name, tick, events)
        if hasattr(self.monitor, "stamp"):
            self.monitor.stamp(ticket)
        return ticket

    def commit(self, token, ticket, tick=None):
        """Fence a local review receipt against a stale read. No external action is authorized."""
        label(token)
        with self.db:
            self.db.execute("BEGIN IMMEDIATE")
            request = digest(encode(ticket))
            prior = self.db.execute("SELECT request FROM evidence_receipt WHERE scope=? AND token=?",
                                    (self.scope, token)).fetchone()
            if prior:
                require(prior[0] == request, "conflicting receipt")
                return self.replay(token)
            events = self._events()
            tick = self.monitor.commit_tick(events, tick)
            seq = ticket["sequence"]
            nat(seq)
            nat(ticket["tick"])
            require(seq <= len(events) and tick >= ticket["tick"], "invalid ticket horizon")
            original = self._receipt(ticket["rule"], ticket["tick"], events[:seq])
            if hasattr(self.monitor, "stamp"):
                self.monitor.stamp(original)
                require(original["generation"] == ticket.get("generation"), "stale review generation")
            require(encode(original) == encode(ticket), "altered ticket")
            current = self._receipt(ticket["rule"], tick, events)
            require(current["result"]["ready"] and original["result"] == current["result"],
                    "stale or unsupported ticket")
            if hasattr(self.monitor, "confirm"):
                self.monitor.confirm(events, ticket, tick)
            data = encode(current)
            self.db.execute("INSERT INTO evidence_receipt VALUES(?,?,?,?,?)",
                            (self.scope, token, request, data, digest(data)))
            return current

    def replay(self, token):
        label(token)
        row = self.db.execute("SELECT receipt,hash FROM evidence_receipt WHERE scope=? AND token=?",
                              (self.scope, token)).fetchone()
        require(row is not None, "unknown receipt")
        data, fingerprint = row
        doc = json.loads(data)
        events = self._events(historical=True)
        nat(doc["sequence"])
        require(doc["sequence"] <= len(events) and digest(data) == fingerprint and doc["result"]["ready"] and
                encode(self._receipt(doc["rule"], doc["tick"], events[:doc["sequence"]])) == data,
                "receipt cannot be replayed")
        return doc
