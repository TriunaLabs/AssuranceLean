"""Compare signed research and prior-use histories against a separate finite evaluator."""
import sqlite3
import unittest
from dataclasses import replace

from securesystemslib.signer import CryptoSigner

from demo_revalidation import profile, sign
from demo_support_changes import MockGrant, MockReviewSink, binding
from revalidation import Ledger, ROLES


def reference(policy, events, tick):
    """Interpret raw rules recursively, without the host path expansion or Lean statuses."""
    live, veto, retired = set(), set(), set()
    for e in events:
        if e["start"] > tick:
            continue
        pin = tuple(sorted(e["pin"].items()))
        if e["kind"] == "retire":
            retired.add(pin)
        elif tick < e["expiry"]:
            (live if e["kind"] == "support" else veto).add(pin)
    live -= retired | veto

    def solve(name):
        rule = policy.rules[name]
        support = set()
        for group in rule.groups:
            candidates = {tuple(sorted(p.wire().items())) for p in group}
            if veto & candidates or not live & candidates:
                return None
            support.update(live & candidates)
        for parent in rule.requires:
            found = solve(parent)
            if not found:
                return None
            support.update(found)
        return support or None

    return {n: solve(n) for n in policy.rules}


class Controls(unittest.TestCase):
    def exercise(self, name):
        keys = {r: CryptoSigner.generate_ed25519() for r in ROLES.values()}
        roots = {"keys": {r: dict(id=k.public_key.keyid, key=k.public_key.to_dict()) for r, k in keys.items()}}
        policy, values, fixed, primary, backup, _, _, final, _ = profile(name)
        db = sqlite3.connect(":memory:")
        self.addCleanup(db.close)
        now = 12
        ledger = Ledger(db, policy, roots, clock=lambda: now, clock_id="fixture")
        watch = ledger.monitor
        sink = MockReviewSink(ledger)
        for i, p in enumerate([*fixed, primary, backup]):
            ledger.append(sign(keys, "support" if p in fixed else "observe", f"p{i}", p, 0,
                               observation=values[p], expiry=20 if p == primary else 50))
        rule = "alternative@1"
        watch.enable()

        def issue(nonce):
            ticket = ledger.inspect(rule, now)
            request = ("reviewer", "stage-summary", nonce, ticket)
            return MockGrant(ledger.scope, watch.latest()["number"], binding(*request), 40), request

        def count():
            return db.execute("SELECT count(*) FROM mock_review_effect").fetchone()[0]

        old, request = issue("first")
        receipt = ledger.commit("past", request[-1])
        now = 20
        # No worker has polled. Consumption must first process the exact expiry.
        self.assertFalse(sink.consume(old, *request))
        self.assertEqual(count(), 0)
        seq = ledger.checkpoint()["sequence"]
        delta = ledger.changes((seq, 12), (seq, now))
        self.assertIn(final + "@1", delta["reopened"])
        self.assertEqual(delta["rebound"], [rule])
        self.assertTrue(delta["current"][rule]["ready"])
        changes = watch.support_changes()
        self.assertEqual([(c["rule"], c["tick"]) for c in changes], [(rule, 20)])
        self.assertEqual([a["state"] for a in changes[0]["after"][0]["alternatives"]],
                         ["expired", "supported"])
        self.assertEqual(ledger.replay("past"), receipt)

        valid, fresh = issue("second")
        for wrong in [replace(valid, scope="elsewhere"), replace(valid, until=now)]:
            self.assertFalse(sink.consume(wrong, *fresh))
        for index in range(3):
            altered = list(fresh)
            altered[index] = "other"
            self.assertFalse(sink.consume(valid, *altered))
        self.assertEqual(count(), 0)
        self.assertTrue(sink.consume(valid, *fresh))
        self.assertFalse(sink.consume(valid, *fresh))

        # A short challenge can begin and end while the worker is asleep.
        ledger.append(sign(keys, "challenge", "challenge", primary, 21, expiry=23, reason="audit"))
        prior, pending = issue("third")
        now = 21
        self.assertIn(rule, watch.enable()["reopened"])
        denied, blocked = issue("blocked")
        self.assertFalse(sink.consume(denied, *blocked))
        now = 23
        self.assertFalse(sink.consume(prior, *pending))
        self.assertTrue(watch.latest()["ready"][rule])
        self.assertEqual(count(), 1)
        events = ledger._events()
        previous = {}
        expected = []
        for batch in watch.audit():
            result = reference(policy, events[:batch["sequence"]], batch["tick"])
            self.assertEqual(batch["ready"], {n: bool(v) for n, v in result.items()})
            for n, pins in result.items():
                if pins and previous.get(n) and previous[n] != pins:
                    expected.append((batch["number"], n))
            previous = result
        self.assertEqual([(c["number"], c["rule"]) for c in watch.support_changes()], expected)
        self.assertEqual(ledger.replay("past"), receipt)
        print(name, "expiry rebound", delta["rebound"], "reopened", delta["reopened"],
              "full reference batches", len(watch.audit()), "mock inserts", count())

    def test_research(self):
        self.exercise("research")

    def test_prior_use(self):
        self.exercise("prior-use")


if __name__ == "__main__":
    unittest.main()
