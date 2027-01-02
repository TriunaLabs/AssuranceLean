"""Local AL-07 shadow attempts. Share the signed Session journal and AL-03 write lock."""
from cryptography.exceptions import InvalidTag
from cryptography.hazmat.primitives.ciphers.aead import AESGCM
from subprocess import SubprocessError

from authority import serialized
from continuation import CORE, Vault, continuity, one, pin
from context_recovery import anchor_at, route, verify_anchor
from documents import fields, label, nat, sha
from evidence_wire import parse
from guarded_review import signed
from records import digest, encode, require

REUSE = "application/vnd.assurance.guarded-reuse.v1+json"
RUNTIME = ("weights", "adapter", "template", "quantization", "format", "positions",
           "attention", "runner", "tokenizer")


def notices(events):
    """Retirement is permanent. Its unused expiry is zero on the wire."""
    return [dict(ref=pin(e["pin"]), kind=e["kind"], start=e["start"], expiry=e.get("expiry",0))
            for e in events]


class Broker:
    """Trusted bootstrap owns read(), which supplies the review, source map and local runtime.
    The worker receives only a disposition. Each attempt needs a distinct authority signature.
    """
    def __init__(self, session, read):
        require(session.context.actor == session.policy.worker, "worker only")
        self.session, self.read = session, read
        self.profile = session.ledger.policy.scope.profile
        self.vaults = {}
        self.pending = {}

    def _sample(self, log, anchor=None):
        s = self.session
        snapshot = s._snapshot(log)
        env, stamp, live = s._basis(log)
        event = s._active(log)
        require(event and event["kind"] == "accepted", "no accepted continuation")
        current = parse(encode(self.read()))
        fields(current, "review", "sources", "runtime", "tokens", "allowed", "head")
        runtime = current["runtime"]
        fields(runtime, *RUNTIME)
        for value in runtime.values():
            sha(value)
        ids = current["tokens"]
        require(type(ids) is list and 0 < len(ids) <= 4096, "missing prefix")
        for token in ids:
            nat(token)
        nat(env["epoch"])
        review = current["review"]
        if self.profile == "research":
            ws, scope = review["claim"]["premises"], review["claim"]["citation"]
        else:
            ws, scope = review["facts"], review["scope"]
        sources = current["sources"]
        fields(sources, *(w["kind"] for w in ws))
        for value in sources.values():
            sha(value)
        require(all(pin(w["body"]) == w["digest"] for w in ws), "unbound statement")
        now = s.ledger.monitor._now()
        journal = s.ledger._events()
        events = notices(journal)
        fresh, lineage = snapshot["fresh"], event["basis"] == live
        manifest = pin([event["head"],live,current["head"],review,sources])
        projection = None
        if anchor is not None:
            verify_anchor(anchor,journal,stamp,event)
            require(not s.policy.enterprise, "selective reuse requires a local session")
            state = s.ledger.monitor.latest()
            fresh = (not state["fenced"] and state["sequence"] == snapshot["sequence"] and
                     state["evidenceHead"] == stamp["head"])
            lineage = event.get("continuity") == continuity(env,stamp,s.scope)
            needed,vetoes = route(s.ledger.policy,s.target,sources,journal)
            projection = dict(since=anchor["since"],needed=needed,vetoes=vetoes)
            # Only the changing evidence cursor is projected away. The original signed
            # prefix, accepted continuation, review and source choices stay fixed.
            manifest = pin(["selective/1",event["head"],anchor,review,sources,needed])
        valid = (fresh and snapshot["ready"] and
                 current["head"] == snapshot["snapshot"]["head"] == stamp["head"] and
                 env["profile"] == self.profile and env["provider"] == "local" and
                 env["route"] == "shadow" and env["covered"] is True and
                 s.policy.covered and s.policy.capable and s.policy.accepted and s._state(log)[3])
        key = dict(tenant=pin(s.ledger.policy.scope.workspace), purpose=pin(s.ledger.policy.purpose),
                   policy=pin([s.config, env["policy"], env["lpc"]]), epoch=env["epoch"],
                   runtime=pin(runtime), model=pin([env["model"],runtime["weights"]]),
                   tokenizer=runtime["tokenizer"], tokens=pin(ids),
                   manifest=manifest)
        identity = dict(profile=self.profile, scope=scope, stored=key,
                        exhibits=[[w["kind"],w["digest"]] for w in ws])
        expiry = min(event["expiry"],snapshot["nextDue"])
        handshake = dict(actual=key["manifest"],mandatory=list(CORE),retained=list(CORE),
                         known=valid, lineageOK=lineage, skill=env["tools"] == ["status"],
                         consent=env["consent"] is True, receiver=env["covered"] is True,
                         grant=s._state(log)[3],now=now,expiry=expiry)
        return identity, handshake, current, env["vaultKey"], events, projection

    def proposal(self, operation, expiry, *, recoverable=False):
        """Unsigned binding for the authority to inspect. Does not create a reusable entry."""
        label(operation)
        nat(expiry)
        s = self.session
        with serialized(s.db):
            log = s._load()
            anchor = None
            if recoverable:
                snapshot = s._snapshot(log)
                require(snapshot["fresh"] and snapshot["ready"], "fresh acceptance required")
                anchor = anchor_at(snapshot,s.ledger.monitor._now())
            identity = self._sample(log,anchor)[0]
            if recoverable:
                identity["anchor"] = anchor
            return dict(schema="reuse/2" if recoverable else "reuse/1", operation=operation, session=s.scope,
                        worker=s.context.actor, expires=expiry, **identity)

    def step(self, raw, command):
        require(command in ("build","restore","dispatch","finish"),"unknown command")
        s = self.session
        permit = signed(raw,s.roots,"authority",REUSE)
        selective = permit["schema"] == "reuse/2"
        fields(permit,"schema","operation","session","worker","expires","profile","scope","stored","exhibits",
               *(["anchor"] if selective else []))
        anchor = permit.get("anchor")
        if selective:
            fields(anchor,"head","sequence","generation","since")
        require(permit["schema"] in ("reuse/1","reuse/2") and permit["session"] == s.scope and
                permit["worker"] == s.context.actor and permit["profile"] == self.profile,
                "wrong reuse authority")
        nat(permit["expires"])
        label(permit["operation"])
        op = pin(permit["operation"])
        if selective:
            # Publish any changes and elapsed deadlines before taking the broker lock.
            s.ledger.monitor.enable()
        with serialized(s.db):
            log = s._load()
            if selective:
                state = s.ledger.monitor.latest()
                if state["pending"] or state["overdue"]:
                    return dict(phase="deferred",reason="pending-revalidation",action="hold")
            previous = next((e for e in reversed(log) if e.get("attempt") == op),None)
            prior = previous["phase"] if previous else "new"
            require(prior not in ("accepted","quarantined") and
                    (not previous or previous["permit"] == pin(permit)), "spent or changed permit")
            vault = self.vaults.get(op)
            phase, reason, deadline = "quarantined", "unavailable", None
            output = None
            try:
                first = self._sample(log,anchor)
                identity, hand, current, key_id, events, projection = first
                rebuilding = selective and previous is not None and vault is None
                guarded = command == "build" or rebuilding or bool(vault and vault.key and vault.key_id == key_id)
                request = dict(stored=permit["stored"],live=identity["stored"],
                               handshake=dict(hand,expected=permit["stored"]["manifest"]),
                               profile=permit["profile"],scope=permit["scope"],exhibits=permit["exhibits"],
                               expires=permit["expires"],guarded=guarded,reuseGrant=current["allowed"] is True)
                links = [[role,current["sources"][role]] for role,_ in identity["exhibits"]]
                boundary = dict(prior=prior,command=command,request=request,links=links,events=events)
                if selective:
                    history = [e for e in log if e.get("attempt") == op]
                    require(all(e["permit"] == pin(permit) and e["phase"] in ("built","restored","running")
                                for e in history), "invalid checkpoint")
                    checkpoint = dict(boundary=boundary,commands=[e["command"] for e in history],**projection)
                    verdict = one("recover-"+self.profile,[checkpoint,current["review"]])
                else:
                    verdict = one("broker-"+self.profile,[boundary,current["review"]])
                reason = "review-or-permission"
                if verdict in ("built","restored","running","accepted"):
                    data = encode(current["tokens"])
                    if verdict == "built" or rebuilding:
                        vault = Vault(s.scope,key_id,data)
                    if verdict != "built":
                        plain = AESGCM(vault.key).decrypt(vault.iv,vault.sealed,s.scope.encode())
                        require(plain == data and digest(plain) == vault.source, "changed local state")
                    if verdict in ("running","accepted"):
                        # Deterministic local shadow work. Never send tokens to a provider.
                        output = pin([pin(permit),digest(plain),pin(current["review"])])
                        if verdict == "accepted":
                            if selective:
                                require(previous["commitment"] == pin([op,output]), "changed checkpoint")
                            if not rebuilding:
                                require(self.pending.get(op) == output, "missing or changed result")
                    # Re-read after Lean and local cryptography, before committing any transition.
                    reason = "changed-during-check"
                    if encode(self._sample(log,anchor)) == encode(first):
                        deadline = min(permit["expires"],hand["expiry"])
                        phase, reason = verdict, "checked"
            except (ValueError,KeyError,TypeError,InvalidTag,SubprocessError,OSError):
                reason = "unavailable"
            s._record(log,"context-reuse",attempt=op,permit=pin(permit),phase=phase,
                      command=command,commitment=pin([op,output]) if selective and phase=="running" else None,
                      reason=reason,deadline=deadline,result=output if phase == "accepted" else None)
        if phase in ("quarantined","accepted"):
            self.vaults.pop(op,None)
            self.pending.pop(op,None)
            if vault:
                vault.erase()
        else:
            self.vaults[op] = vault
            if phase == "running":
                self.pending[op] = output
        return dict(phase=phase,reason=reason,action="hold")
