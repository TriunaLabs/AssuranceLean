"""Scoped local continuation. Host-owned policy, separate keys and no executable skill content."""
from dataclasses import dataclass
import json
import os
import subprocess

from cryptography.hazmat.primitives.ciphers.aead import AESGCM
from authority import ENGINE, file_hash, serialized
from documents import fields, label, nat, sha
from evidence_wire import parse
from guarded_review import Guard, signed
from records import digest, encode, require

ENGINE = ENGINE.with_name("context_check" + ENGINE.suffix)
OFFER = "application/vnd.assurance.continuation.v1+json"
OWNER = "application/vnd.assurance.intent-pin.v1+json"
ACK = "application/vnd.assurance.receiver.v1+json"
SKILL = "application/vnd.assurance.skill-review.v1+json"
NATIVE = "application/vnd.assurance.local-resume.v1+json"
CORE = ("objective", "finding", "rationale", "correction", "unknown", "next", "prerequisite")
KINDS = ("text", "native", "file", "attachment", "memory", "tool", "summary", "cache",
         "embedding", "hash", "copy", "checkpoint", "audit")
TRANSFORMS = ("summary", "cache", "embedding", "hash", "copy", "checkpoint", "audit")


def pin(value):
    return digest(encode(value))


def check(mode, rows):
    payload = encode([mode, rows])
    require(len(payload) <= 2000000 and len(rows) <= 4096, "checker budget")
    result = subprocess.run([str(ENGINE)], input=payload+b"\n", timeout=60,
                            check=True, capture_output=True)
    answers = json.loads(result.stdout)
    require(type(answers) is list and len(rows) == len(answers), "missing verdict")
    return answers


def one(mode, row):
    return check(mode, [row])[0]


def classification(obj):
    fields(obj, "sensitivity", "native", "trusted", "purposes", "audience", "expiry")
    nat(obj["sensitivity"])
    nat(obj["expiry"])
    for k in ("native", "trusted"):
        require(type(obj[k]) is bool, "invalid trust")
    for k in ("purposes", "audience"):
        require(type(obj[k]) is list, "invalid permission")
        for value in obj[k]:
            label(value)
    return obj


def derive(records, scope):
    """Topological, exact revision references only. Caller supplies verified roots."""
    require(type(records) is list and 0 < len(records) <= 64, "missing lineage")
    table = {}
    for r in records:
        fields(r, "scope", "key", "revision", "kind", "parents", "body", "label")
        k = r["key"]
        label(k)
        nat(r["revision"])
        sha(r["body"])
        require(k not in table and r["revision"] > 0 and r["scope"] == scope, "lineage conflict")
        kind = r["kind"]
        require(kind in KINDS and type(r["parents"]) is list and len(r["parents"]) <= 8 and
                bool(r["parents"]) == (kind in TRANSFORMS), "unknown transform or parent")
        result = classification(r["label"])
        if kind == "native":
            require(result["native"], "unmarked native source")
        for ref in r["parents"]:
            fields(ref, "key", "pin")
            parent = table.get(ref["key"])
            require(parent and parent["pin"] == ref["pin"], "unbound ancestor")
            result = one("derive", [result, parent["label"]])
        table[k] = dict(pin=pin(r), label=result)
    return table


def portable(records, scope, recipient, tick):
    table = derive(records, scope)
    queries = [dict(label=v["label"], recipient=recipient, purpose="review", now=tick, ceiling=1)
               for v in table.values()]
    return dict(zip(table, check("project", queries), strict=True))


def package(tree):
    fields(tree, "SKILL.md", "manifest", "lock")
    manifest = tree["manifest"]
    fields(manifest, "name", "version", "source", "tools", "read", "write", "sinks", "profile")
    for key in ("name", "version", "source"):
        label(manifest[key])
    require(manifest["profile"] == "local-shadow" and manifest["tools"] == ["status"] and
            manifest["read"] == ["review-state"] and manifest["write"] == [] and
            manifest["sinks"] == ["reviewer"], "unsupported capability")
    require(type(tree["SKILL.md"]) is str and type(tree["lock"]) is dict, "invalid package")
    return pin({k: pin(v) for k, v in sorted(tree.items())})


def intent(contract):
    """Read the identity of a host-validated LPC 0.5 document. Never apply a patch."""
    require(contract["lpc_version"] == "0.5" and contract["status"] == "active", "inactive intent")
    nat(contract["revision"])
    label(contract["contract_id"])
    label(contract["objective"]["statement"])
    return dict(contract=contract["contract_id"], revision=contract["revision"],
                objective=pin(contract["objective"]), document=pin(contract))


@dataclass(frozen=True)
class Environment:
    # A trusted accessor supplies current receiver rights and actual package bytes.
    read: object
    accepted: str


def binding(env, stamp, scope):
    fields(env, "lpc", "receiver", "sender", "tools", "profile", "provider", "model", "schema",
           "consent", "covered", "skill", "vaultKey", "route", "policy", "proof", "epoch")
    return pin([env, stamp, scope, file_hash(ENGINE)])


def continuity(env, stamp, scope):
    """Keep every non-evidence control pinned when a selective grant permits journal extension."""
    return pin([scope,env,stamp["incarnation"],stamp["revision"],file_hash(ENGINE)])


class Session(Guard):
    def __init__(self, ledger, policy, roots, context, environment):
        super().__init__(ledger, policy, roots, context)
        self.environment = environment
        sha(environment.accepted)
        self.config = pin([self.config, "session/1", environment.accepted])

    def _state(self, log):
        jobs, nonces, revision, running = super()._state(log)
        return jobs, nonces, revision + sum(e["kind"] == "withdrawn" for e in log), running

    def _basis(self, log):
        env = parse(encode(self.environment.read()))
        s = self.ledger.monitor.latest()
        stamp = dict(generation=s["generation"], head=s["evidenceHead"], revision=self._state(log)[2],
                     incarnation=self.policy.incarnation)
        return env, stamp, binding(env, stamp, self.scope)

    def _active(self, log):
        return next((x for x in reversed(log) if x["kind"] in ("accepted", "withdrawn")), None)

    def payload(self, stamp):
        return encode(dict(schema="session-review/1",objective=self.target,
                           intent=self.environment.accepted,evidenceHead=stamp["head"],action="hold"))

    def _eligible(self, env, core):
        return True

    def _deployment(self, log, due):
        ok, due = super()._deployment(log, due)
        event = self._active(log)
        if not ok or not event or event["kind"] != "accepted":
            return False, due
        env, stamp, live = self._basis(log)
        expiry = event["expiry"]
        return (event["basis"] == live and self.ledger.monitor._now() < expiry,
                expiry if due is None else min(due, expiry))

    def withdraw(self):
        self._operator()
        with serialized(self.db):
            self._record(self._load(), "withdrawn")

    def accept(self, approval, raw_offer, raw_ack, review, tree, records, core):
        self._operator()
        owner = signed(approval, self.roots, "authority", OWNER)
        offer = signed(raw_offer, self.roots, "issuer", OFFER)
        ack = signed(raw_ack, self.roots, "service", ACK)
        checked = signed(review, self.roots, "ci", SKILL)
        fields(owner, "schema", "scope", "lpc", "skill", "receiver", "required", "content", "expiry")
        fields(offer, "schema", "basis", "lineage", "core", "previous", "expiry")
        fields(ack, "schema", "offer", "receiver", "basis", "ready")
        fields(checked, "schema", "skill", "controls", "expiry")
        require([v["schema"] for v in (owner, offer, ack, checked)] ==
                ["intent/1", "offer/1", "ack/1", "skill/1"], "unsupported receipt")
        for doc in (owner, offer, checked):
            nat(doc["expiry"])
        require(pin(owner) == self.environment.accepted and owner["scope"] == self.scope and
                owner["required"] == list(CORE), "unapproved intent")
        require(offer["lineage"] == pin(records) and offer["core"] == pin(core) and
                ack["offer"] == digest(raw_offer), "changed context")
        require(all(type(k) is str for k in core) and type(core) is dict and
                set(core) <= set(CORE), "unsupported core")
        with serialized(self.db):
            log = self._load()
            env, stamp, basis = self._basis(log)
            active = self._active(log)
            require(active is None or active["kind"] == "withdrawn", "withdraw before replacement")
            require(offer["previous"] == (log[-1]["head"] if log else self.config), "conflict")
            now = self.ledger.monitor._now()
            expiry = min(owner["expiry"], offer["expiry"], checked["expiry"],
                         *(x["label"]["expiry"] for x in records))
            visible = portable(records, self.scope, env["receiver"], now)
            sources = {x["key"]: x["body"] for x in records}
            kept = [k for k in CORE if visible.get(k) and k in core and
                    sources[k] == pin(core[k]) == owner["content"][k]]
            live = self.ledger.monitor.latest()
            require(self.ledger.checkpoint()["head"] == stamp["head"], "changed evidence")
            request = dict(expected=basis, actual=offer["basis"], mandatory=list(CORE), retained=kept,
                           known=not live["fenced"] and live["ready"][self.target] and
                           env["proof"] == self.ledger.policy.proofs.receipt,
                           lineageOK=env["lpc"] == owner["lpc"] and ack["basis"] == basis,
                           skill=package(tree) == owner["skill"] == env["skill"] == checked["skill"]
                           and checked["controls"] == "enforced" and env["tools"] == ["status"],
                           consent=env["consent"] is True, receiver=ack["ready"] is True and
                           ack["receiver"] == env["receiver"] == owner["receiver"] and
                           env["covered"] is True and env["sender"] != env["receiver"],
                           grant=self._state(log)[3] and self.policy.accepted, now=now, expiry=expiry)
            require(one("resume", request) and self._eligible(env,core), "continuation held")
            require(self._basis(log)[2] == basis, "changed session")
            self._record(log, "accepted", basis=basis, expiry=expiry, deadline=expiry,
                         continuity=continuity(env,stamp,self.scope),
                         receipt=pin([digest(x) for x in (approval, raw_offer, raw_ack, review)]),
                         evidence=stamp, lineage=pin(records), content=pin(core))
            # Export only fixed field identifiers. Values remain under receiver custody.
            return dict(schema="portable/1", profile=self.ledger.policy.scope.profile,
                        retained=kept, excluded=len(records)-len(kept), action="hold")

    def status(self, tree, tool):
        require(self.context.actor == self.policy.worker and tool == "status", "blocked skill")
        with serialized(self.db):
            log = self._load()
            live = self._snapshot(log)
            require(live["fresh"] and live["ready"] and self._state(log)[3] and
                    package(tree) == self._basis(log)[0]["skill"], "stale skill")
            return dict(ready=True, action="hold")


class Vault:
    """Ephemeral local provider fixture. The only outward result is an append acknowledgment."""
    def __init__(self, scope, key_id, data):
        self.key_id = key_id
        self.scope = scope
        self.key = AESGCM.generate_key(bit_length=256)
        self.iv = os.urandom(12)
        self.sealed = AESGCM(self.key).encrypt(self.iv, data, scope.encode())
        self.source = digest(data)

    def erase(self):
        self.key = self.sealed = None

    def append(self, session, raw):
        session._operator()
        permit = signed(raw, session.roots, "authority", NATIVE)
        fields(permit, "schema", "basis", "scope", "parent", "edge", "nonce", "expiry")
        nat(permit["expiry"])
        label(permit["nonce"])
        with serialized(session.db):
            log = session._load()
            state = session._snapshot(log)
            env, _, basis = session._basis(log)
            require(state["fresh"] and state["ready"] and session._state(log)[3] and self.key and
                    permit["schema"] == "native/1" and self.key_id == env["vaultKey"] and
                    permit["scope"] == self.scope == session.scope and permit["basis"] == basis and
                    permit["parent"] == self.source and permit["edge"] == "append-review" and
                    permit["expiry"] <= state["nextDue"], "native hold")
            token = pin(permit["nonce"])
            require(not any(x.get("nativeNonce") == token or x.get("nativeParent") == self.source
                            for x in log), "replay")
            content = AESGCM(self.key).decrypt(self.iv, self.sealed, self.scope.encode())
            require(digest(content) == self.source, "invalid state")
            session._record(log, "native-append", nativeNonce=token, nativeParent=self.source,
                            deadline=permit["expiry"])
            return "acknowledged"
