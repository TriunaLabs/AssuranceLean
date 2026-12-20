"""Negative controls and cross-scope replay for the local shared evidence ledger."""
from copy import deepcopy
from dataclasses import replace
import sqlite3
import unittest

from securesystemslib.exceptions import VerificationError
from securesystemslib.signer import CryptoSigner

from demo_revalidation import profile, sign
from records import digest
from revalidation import Ledger, Policy, ROLES, Rule


class Controls(unittest.TestCase):
    def setUp(self):
        self.db = sqlite3.connect(":memory:")
        self.addCleanup(self.db.close)
        self.keys = {role: CryptoSigner.generate_ed25519() for role in ROLES.values()}
        self.roots = {"keys": {role: dict(id=k.public_key.keyid, key=k.public_key.to_dict())
                               for role, k in self.keys.items()}}

    def open(self, name):
        self.fixture = profile(name)
        policy, values, fixed, self.pin, self.backup, self.next, _, decision, _ = self.fixture
        self.ledger = Ledger(self.db, policy, self.roots)
        self.rule = decision + "@1"
        for i, p in enumerate(fixed):
            self.ledger.append(sign(self.keys, "support", str(i), p, 0, expiry=50, observation=values[p]))

    def observed(self, p=None, token="primary", **overrides):
        p = p or self.pin
        fields = dict(expiry=20, observation=self.fixture[1][p]) | overrides
        return sign(self.keys, "observe", token, p, 10, **fields)

    def test_scoped_signatures(self):
        self.open("research")
        signed = self.observed()
        scope = self.pin.scope
        for other in [replace(scope, workspace="other"), replace(scope, profile="prior-use"),
                      replace(scope, subject="pooled")]:
            with self.assertRaisesRegex(ValueError, "wrong evidence scope"):
                self.ledger.append(sign(self.keys, "observe", "foreign", replace(self.pin, scope=other), 10,
                                        observation=self.fixture[1][self.pin], expiry=20))
        self.open("prior-use")
        with self.assertRaisesRegex(ValueError, "wrong evidence scope"):
            self.ledger.append(signed)
        self.assertFalse(self.ledger.inspect(self.rule, 12)["result"]["ready"])

    def test_admission_and_idempotency(self):
        self.open("prior-use")
        initial = self.ledger.checkpoint()
        with self.assertRaises(VerificationError):
            self.ledger.append(self.observed(role="ci"))
        with self.assertRaisesRegex(ValueError, "source role"):
            self.ledger.append(sign(self.keys, "support", "self", self.pin, 10, expiry=20,
                                    observation=self.fixture[1][self.pin]))
        with self.assertRaisesRegex(ValueError, "digest"):
            self.ledger.append(self.observed(observation="different bytes"))
        with self.assertRaisesRegex(ValueError, "interval"):
            self.ledger.append(self.observed(expiry=10))
        self.assertEqual(self.ledger.checkpoint(), initial)
        seq = self.ledger.append(self.observed())
        self.assertEqual(seq, self.ledger.append(self.observed()))
        with self.assertRaisesRegex(ValueError, "idempotency"):
            self.ledger.append(self.observed(expiry=21))
        with self.assertRaisesRegex(ValueError, "immutable"):
            self.ledger.append(self.observed(token="new-id", expiry=21))
        with self.assertRaisesRegex(ValueError, "policy pins different bytes"):
            self.ledger.append(sign(self.keys, "observe", "swap",
                replace(self.pin, artifact=digest(b"other")), 10, expiry=20, observation="other"))
        self.assertEqual(self.ledger.checkpoint()["sequence"], seq)

    def test_time_and_notice_fence(self):
        for name in ("research", "prior-use"):
            with self.subTest(profile=name):
                self.open(name)
                with self.assertRaisesRegex(ValueError, "unsupported"):
                    self.ledger.commit("attempt", self.ledger.inspect(self.rule, 12), 12)
                self.ledger.append(self.observed())
                ticket = self.ledger.inspect(self.rule, 12)
                forged = deepcopy(ticket)
                forged["result"]["groups"] = []
                with self.assertRaisesRegex(ValueError, "altered"):
                    self.ledger.commit("attempt", forged, 12)
                with self.assertRaisesRegex(ValueError, "stale"):
                    self.ledger.commit("attempt", ticket, 20)
                # An unrelated observation advances the global sequence but leaves this receipt usable.
                self.ledger.append(self.observed(self.backup, "backup"))
                accepted = self.ledger.commit("good", ticket, 13)
                self.assertGreater(accepted["sequence"], ticket["sequence"])
                self.ledger.append(sign(self.keys, "challenge", "counter", self.pin, 11,
                                        expiry=19, reason="conflicting evidence"))
                with self.assertRaisesRegex(ValueError, "stale"):
                    self.ledger.commit("attempt", ticket, 13)
                self.assertEqual(self.ledger.replay("good"), accepted)
                self.assertEqual(self.ledger.commit("good", ticket, 19), accepted)
                with self.assertRaisesRegex(ValueError, "conflicting receipt"):
                    self.ledger.commit("good", forged, 19)
                self.assertFalse(self.ledger.inspect("alternative@1", 13)["result"]["ready"])
                self.assertTrue(self.ledger.inspect(self.rule, 19)["result"]["ready"])
                self.assertEqual(self.db.execute("SELECT count(*) FROM evidence_receipt WHERE token='attempt'")
                                 .fetchone()[0], 0)

    def test_versions(self):
        self.open("research")
        self.ledger.append(self.observed())

        def retire(successor, start=12, token="notice"):
            return sign(self.keys, "retire", token, self.pin, start,
                        replacement=successor.wire(), reason="later review")

        with self.assertRaisesRegex(ValueError, "both signed"):
            self.ledger.append(retire(self.next))
        self.ledger.append(self.observed(self.next, "v2"))
        for invalid in [self.pin, self.backup, replace(self.next, revision=3)]:
            with self.assertRaisesRegex(ValueError, "successor"):
                self.ledger.append(retire(invalid))
        with self.assertRaisesRegex(ValueError, "effective window"):
            self.ledger.append(retire(self.next, 20))
        self.ledger.append(retire(self.next))
        with self.assertRaisesRegex(ValueError, "already superseded"):
            self.ledger.append(retire(self.next, token="again"))
        self.assertTrue(self.ledger.inspect(self.rule, 11)["result"]["ready"])
        self.assertFalse(self.ledger.inspect(self.rule, 12)["result"]["ready"])
        self.assertTrue(self.ledger.inspect(self.rule.replace("@1", "@2"), 12)["result"]["ready"])

    def test_challenge_overlaps_retirement(self):
        for name in ("research", "prior-use"):
            with self.subTest(profile=name):
                self.open(name)
                for p, token in [(self.pin, "primary"), (self.backup, "backup"), (self.next, "new")]:
                    self.ledger.append(self.observed(p, token))
                self.ledger.append(sign(self.keys, "challenge", "adverse", self.pin, 11,
                                        expiry=15, reason="pending review"))
                seq = self.ledger.append(sign(self.keys, "retire", "notice", self.pin, 12,
                                              replacement=self.next.wire(), reason="record corrected"))
                # Retirement cannot silence a challenge and unlock an alternate path.
                self.assertFalse(self.ledger.snapshot(12)["alternative@1"]["ready"])
                self.assertEqual(self.ledger.changes((seq, 12), (seq, 15))["restored"], ["alternative@1"])
                self.assertFalse(self.ledger.snapshot(15)[self.rule]["ready"])

    def test_graph_controls(self):
        self.open("research")
        scope = self.pin.scope
        with self.assertRaisesRegex(ValueError, "cycle"):
            Policy(scope, [Rule("a@1", requires=("b@1",)), Rule("b@1", requires=("a@1",))])
        with self.assertRaisesRegex(ValueError, "vacuous"):
            Policy(scope, [Rule("a@1", mentions=("a@1",))])
        with self.assertRaisesRegex(ValueError, "empty"):
            Policy(scope, [Rule("a@1", ((),))])
        with self.assertRaisesRegex(ValueError, "predicate"):
            Policy(scope, [Rule("a@1", ((self.pin, self.fixture[2][0]),))])
        with self.assertRaisesRegex(ValueError, "unknown"):
            Policy(scope, [Rule("a@1", requires=("b@1",))])
        policy = Policy(scope, [Rule("a@1", ((self.pin,),), mentions=("b@1",)),
                                Rule("b@1", ((self.backup,),), mentions=("a@1",))])
        self.assertEqual(policy.affected([self.pin]), ["a@1"])
        with self.assertRaisesRegex(ValueError, "policy"):
            Ledger(self.db, policy, self.roots)

    def test_integrity(self):
        self.open("prior-use")
        with self.assertRaisesRegex(ValueError, "unknown receipt"):
            self.ledger.replay("absent")
        self.ledger.append(self.observed())
        self.ledger.commit("review", self.ledger.inspect(self.rule, 11), 11)
        with self.db:
            self.db.execute("UPDATE evidence_receipt SET hash='changed'")
        with self.assertRaisesRegex(ValueError, "replayed"):
            self.ledger.replay("review")
        with self.db:
            self.db.execute("UPDATE evidence_event SET previous='changed' WHERE seq=2")
        with self.assertRaisesRegex(ValueError, "integrity"):
            self.ledger.snapshot(11)


if __name__ == "__main__":
    unittest.main()
