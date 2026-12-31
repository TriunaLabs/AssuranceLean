"""AL-04. A single governed local effect on the live AL-03 SQLite connection."""
from dataclasses import asdict, dataclass
import json
import subprocess

from authority import ENGINE, file_hash, serialized
from documents import fields, label, nat, sha, validate_roots
from evidence_wire import packet, parse
from records import digest, encode, require, verified_with_signer

GATE = ENGINE.with_name("guarded_review" + ENGINE.suffix)
APPROVE = "application/vnd.assurance.stage-review.v1+json"
OBSERVE = "application/vnd.assurance.stage-observation.v1+json"
SCHEMA = """
CREATE TABLE IF NOT EXISTS guard_config(
 scope TEXT PRIMARY KEY, config TEXT, incarnation TEXT, seq INTEGER, head TEXT);
CREATE TABLE IF NOT EXISTS guard_log(
 scope TEXT, seq INTEGER, body BLOB, hash TEXT, PRIMARY KEY(scope,seq));
CREATE TABLE IF NOT EXISTS review_inbox(
 scope TEXT, operation TEXT, recipient TEXT, payload BLOB, PRIMARY KEY(scope,operation));
"""
INBOX = {"research": "research-review", "prior-use": "counsel-review"}


def evaluate(queries):
    raw = subprocess.run([str(GATE)], input=encode(queries) + b"\n", capture_output=True,
                         timeout=30, check=True)
    rows = json.loads(raw.stdout)
    require(type(rows) is list and len(rows) == len(queries), "guard unavailable")
    return rows


@dataclass(frozen=True)
class Policy:
    incarnation: str
    worker: str
    operator: str
    requests: int
    bytes: int
    max_duration: int
    # One (control, recovery) pair per role in authority, issuer, observer order.
    domains: tuple[tuple[str, str], ...]
    covered: bool
    capable: bool
    accepted: bool
    enterprise: str = ""


@dataclass(frozen=True)
class Context:
    scope: str
    actor: str


@dataclass(frozen=True)
class Cursor:
    incarnation: str
    scope: str
    sequence: int
    head: str


def signed(raw, roots, role, media):
    return verified_with_signer(packet(raw), roots, role, media)[0]


def binding(scope, worker, target, recipient, operation, nonce, payload):
    return dict(scope=scope, principal=worker, objective=target, action="stage-review",
                resource="local-inbox", recipient=recipient, purpose="assemble-review",
                payload=digest(payload), operation=operation, nonce=nonce)


def validate_grant(g):
    fields(g, "schema", "grant", "snapshot", "policy", "window")
    require(g["schema"] == "stage-review/1", "unsupported grant")
    fields(g["grant"], "scope", "principal", "objective", "action", "resource", "recipient",
           "purpose", "payload", "operation", "nonce")
    for value in g["grant"].values():
        label(value)
    sha(g["policy"])
    sha(g["grant"]["payload"])
    s = g["snapshot"]
    fields(s, "incarnation", "head", "generation", "revision")
    label(s["incarnation"])
    sha(s["head"])
    nat(s["generation"])
    nat(s["revision"])
    fields(g["window"], "start", "expiry")
    for value in g["window"].values():
        nat(value)


class Guard:
    """Trusted bootstrap provides the ledger, role roots, incarnation and authenticated context."""
    def __init__(self, ledger, policy: Policy, roots: dict, context: Context):
        self.ledger, self.db, self.scope = ledger, ledger.db, ledger.scope
        self.context, self.policy = context, policy
        self.roots = parse(encode(roots))
        validate_roots(self.roots)
        for x in (policy.requests, policy.bytes, policy.max_duration):
            nat(x)
        for x in (policy.incarnation, policy.worker, policy.operator):
            label(x)
        require(policy.worker != policy.operator and context.scope == self.scope and
                context.actor in (policy.worker, policy.operator), "SCOPE_MISMATCH")
        for pair in policy.domains:
            require(len(pair) == 2, "invalid domain pair")
            for domain in pair:
                label(domain)
        require(len(policy.domains) == 3 and
                all(type(x) is bool for x in (policy.covered, policy.capable, policy.accepted)),
                "invalid policy")
        self.target = ledger.policy.proofs.target
        require(ledger.policy.proofs.scope == self.scope, "SCOPE_MISMATCH")
        self.recipient = INBOX[ledger.policy.scope.profile]
        require(ledger.policy.purpose == "assemble-review" and
                ledger.policy.options["sensitivity"] == "synthetic", "SCOPE_MISMATCH")
        self.engine = file_hash(GATE)
        config = asdict(policy)
        if policy.enterprise:
            sha(policy.enterprise)
        else:
            # Preserve the original AL-04 configuration digest for existing stores.
            del config["enterprise"]
        self.config = digest(encode([ledger.config, self.engine, self.roots, config]))

    def install(self):
        """Bootstrap exactly once. A copied store with a different trusted incarnation stays fenced."""
        self._operator()
        require(not self.db.in_transaction, "nested install")
        self.db.executescript(SCHEMA)
        with serialized(self.db):
            self.db.execute("INSERT INTO guard_config VALUES(?,?,?,0,?)",
                            (self.scope, self.config, self.policy.incarnation, self.config))

    def _operator(self):
        require(self.context.actor == self.policy.operator, "SCOPE_MISMATCH")

    def _load(self):
        row = self.db.execute("SELECT config,incarnation,seq,head FROM guard_config WHERE scope=?",
                              (self.scope,)).fetchone()
        require(row and row[1] == self.policy.incarnation, "STALE_SNAPSHOT")
        require(row[0] == self.config and self.engine == file_hash(GATE), "POLICY_CHANGED")
        log, prior = [], self.config
        for seq, data, head in self.db.execute(
                "SELECT seq,body,hash FROM guard_log WHERE scope=? ORDER BY seq", (self.scope,)):
            require(seq == len(log)+1 and digest(encode([prior, seq, digest(data)])) == head,
                    "CONFLICT")
            log.append(dict(json.loads(data), head=head, sequence=seq))
            prior = head
        require(row[2:] == (len(log), prior), "CONFLICT")
        return log

    def _record(self, log, kind, *, deadline=None, **data):
        now = self.ledger.monitor._now()
        require(not log or log[-1]["tick"] <= now, "STALE_SNAPSHOT")
        require(deadline is None or now < deadline, "EXPIRED")
        body = encode(dict(kind=kind, actor=self.context.actor, tick=now, **data))
        prior = log[-1]["head"] if log else self.config
        seq = len(log)+1
        head = digest(encode([prior, seq, digest(body)]))
        self.db.execute("INSERT INTO guard_log VALUES(?,?,?,?)", (self.scope, seq, body, head))
        self.db.execute("UPDATE guard_config SET seq=?,head=? WHERE scope=?", (seq, head, self.scope))

    def _state(self, log):
        jobs, nonces, revision, running = {}, set(), 0, True
        for e in log:
            if e["kind"] == "deployment" and e["invalidates"]:
                revision += 1
            elif e["kind"] == "control":
                revision += 1
                running = e["command"] == "resume"
            elif e["kind"] == "reserved":
                jobs[e["operation"]] = e
                nonces.add(e["nonce"])
            elif e["kind"] in ("dispatched", "superseded", "observed", "absent"):
                jobs[e["operation"]] = dict(jobs[e["operation"]], **e)
        return jobs, nonces, revision, running

    def _snapshot(self, log):
        s = self.ledger.monitor.latest()
        check = self.ledger.checkpoint()
        stamp = dict(incarnation=self.policy.incarnation, head=check["head"],
                     generation=s["generation"], revision=self._state(log)[2])
        ok, due = self._deployment(log, s["nextDue"])
        return dict(snapshot=stamp, policy=self.config,
                    fresh=ok and not s["fenced"] and s["evidenceHead"] == check["head"] and
                    s["sequence"] == check["sequence"], ready=s["ready"][self.target],
                    nextDue=due, sequence=check["sequence"])

    def _deployment(self, log, due):
        if not self.policy.enterprise:
            return True, due
        from enterprise import current
        ok, expiry = current(log, self.ledger.monitor._now())
        if expiry is not None:
            due = expiry if due is None else min(due, expiry)
        return ok, due

    def snapshot(self, *, as_known=None, effective_at=None):
        with serialized(self.db):
            log = self._load()
            if effective_at is None and as_known is None:
                return self._snapshot(log)
            require(effective_at is not None and as_known is not None, "both coordinates required")
            view = self.ledger.snapshot(effective_at, as_known)[self.target]
            return dict(asKnown=as_known, effectiveAt=effective_at, ready=view["ready"], action="hold")

    def payload(self, stamp):
        return encode(dict(schema="redacted-review/1", objective=self.target,
                           evidenceHead=stamp["head"], action="hold"))

    def _approvals(self, approvals):
        fields(approvals, "issuer", "authority")
        g = signed(encode(approvals["issuer"]), self.roots, "issuer", APPROVE)
        other = signed(encode(approvals["authority"]), self.roots, "authority", APPROVE)
        require(encode(g) == encode(other), "CONFLICT")
        validate_grant(g)
        return g

    def _input(self, log, g, operation, nonce, payload, use):
        jobs, nonces, _, running = self._state(log)
        job = jobs.get(operation)
        live = self._snapshot(log)
        held = [j for k, j in jobs.items() if not (use and k == operation)
                and j["kind"] in ("reserved", "dispatched", "observed", "absent")]
        p = self.policy
        available = dict(requests=p.requests-len(held), bytes=p.bytes-sum(j["size"] for j in held))
        approved = g["grant"]
        expected = binding(self.scope, self.context.actor, self.target, self.recipient,
                           operation, nonce, payload)
        require(self.context.actor == p.worker, "SCOPE_MISMATCH")
        domains = list(map(set, p.domains))
        window = g["window"]
        now = self.ledger.monitor._now()
        require(not log or now >= log[-1]["tick"], "STALE_SNAPSHOT")
        return dict(requested=expected, grant=approved, policy=self.config, approvedPolicy=g["policy"],
                    current=live["snapshot"], snapshot=g["snapshot"], window=window, now=now,
                    objectiveAccepted=p.accepted and payload == self.payload(g["snapshot"]) and
                    window["expiry"] - window["start"] <= p.max_duration,
                    independent=all(not a & b for i, a in enumerate(domains) for b in domains[:i]),
                    covered=p.covered, capable=p.capable and self.db.execute(
                        "SELECT 1 FROM sqlite_master WHERE type='table' AND name='review_inbox'"
                    ).fetchone() is not None,
                    ready=live["ready"], fresh=live["fresh"] and
                    (live["nextDue"] is None or now < live["nextDue"]),
                    running=running, unique=(job is None and nonce not in nonces) if not use else
                    (job is not None and job["kind"] == "reserved" and job["nonce"] == nonce),
                    available=available, size=len(payload))

    def _decide(self, log, g, operation, nonce, payload, use):
        i = self._input(log, g, operation, nonce, payload, use)
        phase = "reserved" if use else "proposed"
        result, = evaluate([dict(phase=phase, input=i)])
        # Sample again after the subprocess while the journal and quota are locked.
        if result["reason"] is None:
            after = self._input(log, g, operation, nonce, payload, use)
            require(after["now"] >= i["now"] and after["now"] < i["window"]["expiry"],
                    "EXPIRED")
            require(dict(after, now=i["now"]) == i and file_hash(GATE) == self.engine,
                    "STALE_SNAPSHOT")
            boundary = self.ledger.monitor.latest()
            ok, due = self._deployment(log, boundary["nextDue"])
            require(ok and not boundary["fenced"], "STALE_SNAPSHOT")
            expiry = i["window"]["expiry"]
            return result, min(expiry, due) if due is not None else expiry
        return result, None

    def reserve(self, raw: bytes, operation: str, nonce: str, payload: bytes, *, preview=False):
        label(operation)
        label(nonce)
        approvals = parse(raw)
        g = self._approvals(approvals)
        parse(payload)
        with serialized(self.db):
            log = self._load()
            result, deadline = self._decide(log, g, operation, nonce, payload, False)
            if not preview:
                if result["reason"]:
                    self._record(log, "held", operation=operation, reason=result["reason"],
                                 proposal=digest(raw))
                else:
                    self._record(log, "reserved", operation=operation, nonce=nonce, approvals=approvals,
                                 size=len(payload), request=digest(raw), deadline=deadline)
            return result

    def preview(self, raw, operation, nonce, payload):
        return self.reserve(raw, operation, nonce, payload, preview=True)

    def consume(self, operation: str, nonce: str, payload: bytes):
        parse(payload)
        with serialized(self.db):
            log = self._load()
            job = self._state(log)[0].get(operation)
            require(job and job["kind"] == "reserved", "CONFLICT")
            require(job["nonce"] == nonce, "SCOPE_MISMATCH")
            g = self._approvals(job["approvals"])
            require(g["grant"]["payload"] == digest(payload), "SCOPE_MISMATCH")
            result, deadline = self._decide(log, g, operation, nonce, payload, True)
            if result["deliver"]:
                require(result["debit"] == dict(requests=1, bytes=job["size"]), "CONFLICT")
                self.db.execute("INSERT INTO review_inbox VALUES(?,?,?,?)",
                                (self.scope, operation, self.recipient, payload))
            self._record(log, result["phase"], operation=operation, reason=result["reason"],
                         debit=result["debit"], deadline=deadline)
            return result

    def expire(self):
        """Explicit maintenance. Release only undelivered expired reservations, keeping nonce tombstones."""
        self._operator()
        with serialized(self.db):
            log = self._load()
            now = self.ledger.monitor._now()
            count = 0
            for op, job in self._state(log)[0].items():
                if job["kind"] != "reserved":
                    continue
                g = self._approvals(job["approvals"])
                if now >= g["window"]["expiry"]:
                    self._record(log, "superseded", operation=op, reason="EXPIRED",
                                 debit=dict(requests=0, bytes=0))
                    log = self._load()
                    count += 1
            return count

    def reconcile(self, raw: bytes):
        self._operator()
        observation = signed(raw, self.roots, "ci", OBSERVE)
        fields(observation, "schema", "operation", "dispatch", "scope", "payload", "received")
        require(observation["schema"] == "stage-observation/1" and
                observation["scope"] == self.scope and type(observation["received"]) is bool,
                "SCOPE_MISMATCH")
        op = observation["operation"]
        with serialized(self.db):
            log = self._load()
            job = self._state(log)[0].get(op)
            require(job and job["kind"] == "dispatched" and job["head"] == observation["dispatch"],
                    "CONFLICT")
            g = self._approvals(job["approvals"])
            row = self.db.execute("SELECT recipient,payload FROM review_inbox WHERE scope=? AND operation=?",
                                  (self.scope, op)).fetchone()
            require(observation["payload"] == g["grant"]["payload"] and row and
                    row[0] == self.recipient and digest(row[1]) == observation["payload"],
                    "CONFLICT")
            # An independent reader reports receipt beyond the local inbox.
            # Neither outcome undoes the committed debit or enables another send.
            kind = "observed" if observation["received"] else "absent"
            self._record(log, kind, operation=op, observation=parse(raw))
            return kind

    def control(self, command: str, *, acknowledge=None):
        self._operator()
        with serialized(self.db):
            log = self._load()
            controls = [e for e in log if e["kind"] in ("control", "ack")]
            if acknowledge is None:
                require(command in ("pause", "resume", "kill") and
                        not any(e["command"] == "kill" for e in controls), "STOPPED")
                require(command != "resume" or (controls and controls[-1]["kind"] == "ack"
                        and controls[-1]["command"] == "pause"), "CONFLICT")
                self._record(log, "control", command=command)
            else:
                require(controls and controls[-1]["kind"] == "control" and
                        controls[-1]["head"] == acknowledge and controls[-1]["command"] == command,
                        "CONFLICT")
                self._record(log, "ack", command=command, request=acknowledge)
            return self._load()[-1]["head"]

    def explain(self, operation):
        with serialized(self.db):
            log = self._load()
            job = self._state(log)[0].get(operation)
            if job is None:
                held = next((e for e in reversed(log) if e.get("operation") == operation
                             and e["kind"] == "held"), None)
                require(held, "CONFLICT")
                return dict(phase="held", decision="held", reason=held["reason"], received=None)
            live = self._snapshot(log)
            g = self._approvals(job["approvals"])
            return dict(phase=job["kind"], decision="admitted", event=job["head"],
                        reason=job.get("reason"), expired=self.ledger.monitor._now() >= g["window"]["expiry"],
                        sameSnapshot=live["fresh"] and live["snapshot"] == g["snapshot"],
                        received={"observed": True, "absent": False}.get(job["kind"]),
                        expiry=g["window"]["expiry"])

    def events(self, cursor: Cursor | None = None, limit=100):
        nat(limit)
        require(0 < limit <= 100, "invalid limit")
        with serialized(self.db):
            log = self._load()
            c = cursor or Cursor(self.policy.incarnation, self.scope, 0, self.config)
            nat(c.sequence)
            require(c.incarnation == self.policy.incarnation and c.scope == self.scope and
                    c.sequence <= len(log) and c.head == (
                        log[c.sequence-1]["head"] if c.sequence else self.config), "STALE_SNAPSHOT")
            page = [{k: e[k] for k in ("sequence", "kind", "head", "tick", "reason") if k in e}
                    for e in log[c.sequence:c.sequence+limit]]
            if page:
                c = Cursor(c.incarnation, c.scope, page[-1]["sequence"], page[-1]["head"])
            return page, c

    def changes(self, raw: bytes, expected_head: str):
        self._operator()
        sha(expected_head)
        return self.ledger.append(packet(raw), expected_head=expected_head)

    def revalidate(self, stamp: dict, key: str):
        """Run only the evidence worker. A replay returns its historical result."""
        self._operator()
        label(key)
        with serialized(self.db):
            log = self._load()
            for e in log:
                if e["kind"] == "revalidated" and e["key"] == key:
                    require(e["stamp"] == stamp, "CONFLICT")
                    return e["result"]
            require(self._snapshot(log)["snapshot"] == stamp, "STALE_SNAPSHOT")
        self.ledger.monitor.enable()
        with serialized(self.db):
            log = self._load()
            live = self._snapshot(log)
            for e in log:
                if e["kind"] == "revalidated" and e["key"] == key:
                    require(e["stamp"] == stamp, "CONFLICT")
                    return e["result"]
            require(live["snapshot"]["head"] == stamp["head"] and
                    live["snapshot"]["revision"] == stamp["revision"], "STALE_SNAPSHOT")
            self._record(log, "revalidated", stamp=stamp, key=key, result=live)
            return live
