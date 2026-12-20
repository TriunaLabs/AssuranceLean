"""Negative controls for signature-bound closure and recurrence across both profiles."""
from dataclasses import replace
import sqlite3
import unittest

from securesystemslib.exceptions import VerificationError

from demo_automatic_revalidation import DemoClock
from demo_resolution import approve, credentials, Example
from demo_revalidation import sign
from resolution import ReviewDesk


class Controls(unittest.TestCase):
    def setUp(self):
        self.keys, self.public = credentials()
        self.db = sqlite3.connect(":memory:")
        self.addCleanup(self.db.close)

    def start(self, name="research"):
        ex = Example(self.db, name, self.public, DemoClock(12))
        ex.start(self.keys)
        self.ex = ex
        self.mid, self.final, self.alt = ex.rules
        self.desk = ex.desk

    def close(self, rule):
        return self.desk.resolve(approve(self.keys, self.desk.queue()[rule]))

    def test_conflict_and_review_order(self):
        for name in ("research", "prior-use"):
            with self.subTest(profile=name):
                self.start(name)
                self.ex.observe(self.keys, self.ex.extra[self.mid][0])
                self.ex.observe(self.keys, self.ex.extra[self.final][0])
                with self.assertRaisesRegex(ValueError, "Lean rejected"):
                    self.close(self.mid)
                self.ex.clock.tick = 15
                self.assertFalse(self.ex.ledger.monitor.enable()["open"])
                self.assertEqual(len(self.desk.queue()), 3)
                with self.assertRaisesRegex(ValueError, "Lean rejected"):
                    self.close(self.alt)
                with self.assertRaisesRegex(ValueError, "Lean rejected"):
                    self.close(self.final)
                self.close(self.mid)
                self.close(self.final)
                self.assertEqual(list(self.desk.queue()), [self.alt])

    def test_signed_scope_and_replay(self):
        self.start()
        self.ex.observe(self.keys, self.ex.extra[self.mid][0])
        self.ex.clock.tick = 15
        form = self.desk.queue()[self.mid]
        packet = approve(self.keys, form)
        with self.assertRaises(VerificationError):
            self.desk.resolve(approve(self.keys | {"reviewer": self.keys["service"]}, form))
        with self.assertRaisesRegex(ValueError, "empty review"):
            self.desk.resolve(approve(self.keys, form, " "))
        original = self.desk.resolve(packet)
        self.assertEqual(self.desk.resolve(packet), original)
        with self.assertRaisesRegex(ValueError, "not open"):
            self.desk.resolve(approve(self.keys, form, "different reason"))
        self.start("prior-use")
        with self.assertRaisesRegex(ValueError, "scope"):
            self.desk.resolve(packet)

    def test_stale_proposal_and_late_challenge(self):
        self.start("prior-use")
        evidence = self.ex.extra[self.mid][0]
        self.ex.observe(self.keys, evidence)
        self.ex.clock.tick = 15
        packet = approve(self.keys, self.desk.queue()[self.mid])
        self.ex.ledger.append(sign(self.keys, "challenge", "late", evidence, 14, expiry=17, reason="inconsistent"))
        with self.assertRaisesRegex(ValueError, "stale"):
            self.desk.resolve(packet)
        with self.assertRaisesRegex(ValueError, "Lean rejected"):
            self.close(self.mid)
        self.ex.clock.tick = 17
        self.close(self.mid)
        self.assertEqual(len(self.desk.audit()["receipts"]), 1)

    def test_lost_follow_up_reopens_dependents_after_restart(self):
        self.start()
        for rule in self.ex.rules:
            self.ex.observe(self.keys, self.ex.extra[rule][0], expiry=17 if rule == self.mid else 40)
        self.ex.clock.tick = 15
        for rule in self.ex.rules:
            self.close(rule)
        restart = Example(self.db, "research", self.public, DemoClock(17))
        queue = restart.desk.queue()
        self.assertEqual(set(queue), {self.mid, self.final})
        self.assertTrue(restart.ledger.monitor.latest()["ready"][self.mid])
        self.assertEqual(queue[self.final]["pending"], [self.mid])
        self.assertEqual(queue[self.final]["followUp"][0]["alternatives"][0]["state"], "predates-review")
        self.assertEqual(queue[self.mid]["followUp"][0]["alternatives"][0]["state"], "expired")

    def test_deadline_fence_and_no_reuse(self):
        self.start("prior-use")
        self.ex.observe(self.keys, self.ex.extra[self.mid][0])
        self.ex.clock.tick = 15
        packet = approve(self.keys, self.desk.queue()[self.mid])
        self.ex.clock.tick = 20
        with self.assertRaisesRegex(ValueError, "stale"):
            self.desk.resolve(packet)
        self.ex.observe(self.keys, self.ex.renewals[0])
        with self.assertRaisesRegex(ValueError, "Lean rejected"):
            self.close(self.mid)
        self.ex.observe(self.keys, self.ex.extra[self.mid][1])
        self.close(self.mid)

    def test_bad_plan_and_damaged_receipt(self):
        self.start()
        ledger = self.ex.ledger
        pin = self.ex.extra[self.mid][0]
        other = replace(pin, scope=replace(pin.scope, subject="pooled"))
        with self.assertRaisesRegex(ValueError, "scope"):
            ReviewDesk(ledger, {self.mid: [[other]]}, self.public["reviewer"])
        with self.assertRaisesRegex(ValueError, "policy"):
            ReviewDesk(ledger, {self.mid: [[pin]]}, self.public["reviewer"])
        with self.assertRaisesRegex(ValueError, "distinct"):
            ReviewDesk(ledger, {}, self.public["roots"]["keys"]["ci"])
        self.ex.observe(self.keys, pin)
        self.ex.clock.tick = 15
        self.close(self.mid)
        with self.db:
            self.db.execute("UPDATE review_closure SET receipt=replace(CAST(receipt AS TEXT),"
                            "'Reviewed the attached','Falsified the attached')")
        with self.assertRaisesRegex(ValueError, "receipt differs"):
            self.desk.audit()


if __name__ == "__main__":
    unittest.main()
