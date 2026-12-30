"""Synthetic end-to-end review and separate proof-tree search over the same signed facts."""
from dataclasses import replace
from pathlib import Path
import sqlite3
import sys
import unittest

from securesystemslib.signer import CryptoSigner

from arguments import Argument, ArgumentPolicy, Claim
from demo_revalidation import profile, sign
from demo_support_changes import MockGrant, MockReviewSink, binding
from evidence_wire import parse
from records import digest, encode, write
from revalidation import Ledger, Pin, ROLES


REPORT = {}


def oracle(rules, events, tick):
    """Enumerate simple proof trees recursively. Never use Lean states or the reverse index."""
    live, challenged, retired = set(), set(), set()
    for e in events:
        if e["start"] > tick:
            continue
        key = encode(e["pin"])
        if e["kind"] == "retire":
            retired.add(key)
        elif e["expiry"] > tick:
            (live if e["kind"] == "support" else challenged).add(key)
    live -= challenged | retired

    def has(p):
        return encode(p.wire()) in live

    def solve(name, ancestors):
        if name in ancestors:
            return False, [], []
        c = rules[name]
        positive, conditional = [], []
        for a in c.arguments:
            if (all(has(p) for p in a.premises + a.guards) and
                    all(solve(parent, ancestors | {name})[0] for parent in a.parents)):
                (conditional if a.guards else positive).append(a.name)
        blocked = any(has(p) or encode(p.wire()) in challenged for p in c.defeaters)
        return bool(positive and not blocked and has(c.mapping) and has(c.coverage)), positive, conditional

    out = {}
    for name, c in rules.items():
        valid, routes, limited = solve(name, set())
        out[name] = valid, routes, limited, valid and has(c.review)
    return out


class Study(unittest.TestCase):
    def setup_profile(self, name):
        policy, self.values, self.fixed, self.primary, self.backup, self.next, _, decision, _ = profile(name)
        self.name = name
        self.scope = policy.scope
        self.clock = 10
        self.keys = {r: CryptoSigner.generate_ed25519() for r in ROLES.values()}
        self.roots = {"keys": {r: dict(id=k.public_key.keyid, key=k.public_key.to_dict())
                               for r, k in self.keys.items()}}
        self.db = sqlite3.connect(":memory:")
        self.addCleanup(self.db.close)

        def extra(key, text):
            p = Pin(self.scope, key, "reviewer" if key == "review" else "fixture", 1, digest(text.encode()))
            self.values[p] = text
            return p

        self.mapping = extra("mapping", "Reviewed mapping of the record to the scoped claim")
        self.coverage = extra("coverage", "All mandatory observations present for the fixture")
        self.review = extra("review", "Synthetic packet review recorded")
        self.guard = extra("guard", "Applies only to the audited subset")
        self.confirm = extra("confirmation", "Independent cohort reconciliation" if name == "research"
                             else "Independent transaction reconciliation")
        self.veto = extra("adverse", "Cohort definition withdrawn" if name == "research"
                          else "Site observation disputed")
        self.target = decision + "@1"

        def claim(key, args, **kwargs):
            return Claim(key, f"Scoped {key} for {self.scope.subject}", args,
                         self.mapping, self.coverage, self.review, **kwargs)

        self.claims = (
            claim("context@1", (Argument("baseline@1", tuple(self.fixed)),)),
            claim(self.target, (
                Argument("direct@1", (self.primary,), ("context@1",)),
                Argument("independent@1", (self.backup, self.confirm), ("context@1",)),
                Argument("limited@1", (self.backup,), ("context@1",), (self.guard,))),
                defeaters=(self.veto,), mentions=("uncertain@1",)),
            claim("uncertain@1", (Argument("cycle-a@1", (self.primary,), ("loop@1",)),),
                  mentions=(self.target,)),
            claim("loop@1", (Argument("cycle-b@1", parents=("uncertain@1",)),)),
            claim("packet@1", (Argument("via-claim@1", parents=(self.target,)),
                               Argument("via-return@1", parents=("return@1",)))),
            claim("return@1", (Argument("return-path@1", parents=("packet@1",)),)),
        )
        self.options = dict(producer="test-harness", purpose="assemble-review", sensitivity="synthetic",
                            recorded=1, observers=("observer", "backup", "reviewer"))
        self.policy = ArgumentPolicy(self.scope, self.claims, **self.options)
        self.ledger = self.open()

    def open(self):
        return Ledger(self.db, self.policy, self.roots, clock=lambda: self.clock, clock_id="fixture")

    def packet(self, pin, token=None, expiry=100, start=1):
        return sign(self.keys, "observe" if pin.source in self.policy.observers else "support",
                    token or f"{pin.predicate}-{pin.source}-{pin.revision}", pin, start,
                    observation=self.values[pin], expiry=expiry)

    def put(self, pin, **kwargs):
        return self.ledger.ingest(encode(self.packet(pin, **kwargs)))

    def scenario(self, name):
        self.setup_profile(name)
        log = []
        ledger = self.ledger

        def examine(label):
            views = ledger.snapshot(self.clock)
            ref = oracle(self.policy.rules, ledger._events(), self.clock)
            for key, (usable, routes, guarded, ready) in ref.items():
                row = views[key]
                self.assertEqual((row["applicable"], row["routes"], row["conditional"], row["ready"]),
                                 (usable, routes, guarded, ready), (label, key))
                self.assertEqual(row["action"], "hold")
            self.assertFalse(views["uncertain@1"]["ready"])
            self.assertFalse(views["loop@1"]["ready"])
            self.assertEqual(views["return@1"]["applicable"], views[self.target]["applicable"])
            self.assertNotIn("via-return@1", views["packet@1"]["routes"])
            view = views[self.target]
            log.append(dict(stage=label, tick=self.clock, sequence=ledger.checkpoint()["sequence"],
                            **{k: v for k, v in view.items() if k != "groups"}))
            return view

        for p in [*self.fixed, self.mapping, self.backup]:
            self.put(p)
        self.put(self.guard, expiry=15)
        self.assertEqual(examine("narrowed")["empirical"], "unresolved")
        self.put(self.coverage)
        limited = examine("conditional")
        self.assertEqual(limited["conditional"], ["limited@1"])
        self.assertFalse(limited["ready"])
        self.put(self.primary, expiry=20)
        self.put(self.confirm)
        observed = examine("unreviewed")
        self.assertTrue(observed["applicable"])
        self.assertFalse(observed["ready"])
        self.put(self.review, expiry=35)
        watch = ledger.monitor
        watch.enable()
        agreed = examine("reviewed")
        self.assertEqual(agreed["routes"], ["direct@1", "independent@1"])
        ticket = ledger.inspect(self.target, self.clock)
        receipt = ledger.commit("accepted", ticket)
        self.assertNotIn(self.values[self.primary].encode(), encode(receipt))
        request = ("reviewer", "stage-summary", "nonce", ticket)
        grant = MockGrant(ledger.scope, watch.latest()["number"], binding(*request), 40)
        self.assertFalse(MockReviewSink(ledger).consume(grant, *request))
        self.clock = 15
        batch = watch.enable()
        self.assertEqual(batch["assessments"][self.target]["conditional"], [])
        self.assertEqual(watch.support_changes(), [])
        self.clock = 20
        watch.enable()
        backup = examine("primary-expired")
        self.assertEqual(backup["routes"], ["independent@1"])
        self.assertTrue(backup["ready"])
        self.assertIn(self.target, {item["rule"] for item in watch.support_changes()})
        with self.assertRaisesRegex(ValueError, "stale"):
            ledger.commit("late", ticket)
        self.put(self.veto, expiry=25)
        hit = examine("defeated")
        self.assertEqual(hit["empirical"], "contradicted")
        self.assertEqual(hit["routes"], ["independent@1"])
        self.assertFalse(hit["ready"])
        self.assertEqual(set(watch.latest()["reopened"]), {self.target, "packet@1", "return@1"})
        self.clock = 25
        watch.enable()
        self.assertTrue(examine("defeater-expired")["ready"])
        self.clock = 35
        watch.enable()
        expired = examine("review-expired")
        self.assertTrue(expired["applicable"])
        self.assertFalse(expired["ready"])
        self.assertEqual(expired["formal"], agreed["formal"])
        self.put(self.next, start=30)
        ledger.append(sign(self.keys, "retire", "withdraw", self.primary, 31,
                           replacement=self.next.wire(), reason="corrected observation"))
        self.assertEqual(examine("superseded")["routes"], ["independent@1"])
        self.assertEqual(self.open().replay("accepted"), receipt)
        self.assertEqual(len(watch.audit()), 8)
        REPORT[name] = log
        print(name, len(log), "snapshots agree with tree search, review and replay controls passed")

    def test_research(self):
        self.scenario("research")

    def test_prior_use(self):
        self.scenario("prior-use")

    def test_conflicting_identity_and_scope_fence(self):
        for name in ("research", "prior-use"):
            self.setup_profile(name)
            for p in [*self.fixed, self.mapping, self.coverage, self.review, self.primary]:
                self.put(p)
            ledger = self.ledger
            ledger.monitor.enable()
            ticket = ledger.inspect(self.target, self.clock)
            past = ledger.commit("historic", ticket)
            self.assertEqual(self.put(self.primary), ticket["sequence"])
            altered = self.packet(self.primary, expiry=88)
            with self.assertRaisesRegex(ValueError, "quarantined"):
                ledger.ingest(encode(altered))
            reopened = self.open()
            self.assertEqual(reopened.quarantine()["attempted"], digest(encode(altered)))
            self.assertEqual(reopened.quarantine()["sequence"], ticket["sequence"])
            self.assertEqual(reopened.replay("historic"), past)
            for f in [lambda: reopened.commit("reuse", ticket), lambda: reopened.snapshot(11),
                      reopened.monitor.latest, lambda: reopened.append(self.packet(self.backup))]:
                with self.assertRaisesRegex(ValueError, "quarantined"):
                    f()
            other = "research" if name == "prior-use" else "prior-use"
            independent = Ledger(self.db, profile(other)[0], self.roots)
            self.assertEqual(independent.checkpoint()["sequence"], 0)

    def test_cross_scope_and_revision_conflict(self):
        self.setup_profile("research")
        p = self.primary
        other = replace(p, scope=replace(self.scope, subject="different"))
        self.values[other] = self.values[p]
        with self.assertRaisesRegex(ValueError, "wrong evidence scope"):
            self.put(other)
        self.assertIsNone(self.ledger.quarantine())
        mismatch = replace(p, artifact=digest(b"changed"))
        self.values[mismatch] = "changed"
        with self.assertRaisesRegex(ValueError, "pinned revision conflict"):
            self.put(mismatch)
        self.assertEqual(self.ledger.quarantine()["sequence"], 0)

    def test_manifest(self):
        self.setup_profile("research")
        old = self.claims[0]
        updated = replace(old, name="context@2", arguments=(replace(old.arguments[0], name="baseline@2"),))
        policy = ArgumentPolicy(self.scope, (*self.claims, updated), **self.options)
        self.assertNotEqual(policy.sha256, self.policy.sha256)
        self.assertEqual(policy.sha256, ArgumentPolicy(self.scope, (updated, *self.claims), **self.options).sha256)
        with self.assertRaisesRegex(ValueError, "trust, policy or engine"):
            Ledger(self.db, policy, self.roots)
        for invalid in [(updated,), (*self.claims, old),
                        (replace(old, arguments=(Argument("empty@1"),)),),
                        (replace(old, arguments=(Argument("dangling@1", parents=("other@1",)),)),)]:
            with self.assertRaises(ValueError):
                ArgumentPolicy(self.scope, invalid, **self.options)
        with self.db:
            self.db.execute("UPDATE evidence_manifest SET body=?", (b"changed",))
        with self.assertRaisesRegex(ValueError, "altered argument manifest"):
            self.open().snapshot(10)

    def test_parser(self):
        self.setup_profile("prior-use")
        for raw in [b'{"n":1,"n":2}', b'{"v":{"a":1,"a":1}}', b'{"x":2.0}', b'{"n":NaN}',
                    b'{"n":1e-3}', b'{"n":9223372036854775808}', b'{"x": 1}', b' ' * 65537,
                    b'{"v":' + b'[' * 12 + b']' * 12 + b'}']:
            with self.assertRaises(ValueError):
                parse(raw)
        data = self.packet(self.primary)
        data["payloadType"] = "unknown/v9"
        with self.assertRaisesRegex(ValueError, "unknown evidence type"):
            self.ledger.ingest(encode(data))
        self.assertIsNone(self.ledger.quarantine())
        self.assertEqual(self.ledger.checkpoint()["sequence"], 0)


if __name__ == "__main__":
    dest = Path(sys.argv.pop()) if len(sys.argv) == 2 and sys.argv[1].endswith(".json") else None
    result = unittest.main(exit=False).result
    if not result.wasSuccessful():
        raise SystemExit(1)
    if dest:
        write(dest, REPORT)
