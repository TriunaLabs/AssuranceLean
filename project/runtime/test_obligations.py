"""Controls for obligation derivation, graph changes, missing sources and review recurrence."""
from dataclasses import replace
import sqlite3
import unittest

from demo_automatic_revalidation import CLOCK, DemoClock
from demo_obligations import Example
from demo_revalidation import sign
from records import digest
from resolution import ReviewDesk
from revalidation import Ledger, Pin, Policy, Rule, Scope
from review_signing import approve, credentials


class Controls(unittest.TestCase):
    def setUp(self):
        self.keys, self.public = credentials()
        self.db = sqlite3.connect(":memory:")
        self.addCleanup(self.db.close)

    def test_graph_alone_keeps_unmatched_obligation(self):
        ex = Example(self.db, "research", self.public, catalog=False)
        ex.start(self.keys)
        ex.clock.tick = 15
        item = ex.desk.queue()[ex.decision]
        duty, = item["obligations"]
        self.assertEqual(duty["path"]["route"], [ex.decision, ex.middle])
        self.assertEqual(duty["path"]["group"][0]["predicate"], "patient-result")
        self.assertEqual(duty["options"], [])
        self.assertFalse(item["configured"])
        self.assertEqual(ex.desk.minimum_evidence()["joint"]["status"], "infeasible")
        with self.assertRaisesRegex(ValueError, "Lean rejected"):
            ex.desk.resolve(approve(self.keys, item))
        with self.assertRaisesRegex(ValueError, "policy"):
            ReviewDesk(ex.ledger, {}, self.public["reviewer"])

    def test_new_graph_with_diamond_and_reference(self):
        scope = Scope("w", "other", "unseen")
        raw = Pin(scope, "signal", "sensor", 1, digest(b"first"))
        recheck = replace(raw, revision=2, artifact=digest(b"second"))
        unrelated = replace(raw, predicate="independent", artifact=digest(b"other"))
        wrong = replace(recheck, source="wrong")
        rules = [Rule("leaf@1", ((raw,),)), Rule("left@1", requires=("leaf@1",)),
                 Rule("right@1", requires=("leaf@1",)), Rule("join@1", requires=("left@1", "right@1")),
                 Rule("note@1", ((unrelated,),), mentions=("join@1",))]
        clock = DemoClock(1)
        ledger = Ledger(self.db, Policy(scope, rules), self.public["roots"], clock=clock, clock_id=CLOCK)
        desk = ReviewDesk.from_graph(ledger, self.public["reviewer"], [wrong, recheck])
        for pin, value in [(raw, "first"), (unrelated, "other")]:
            ledger.append(sign(self.keys, "support", value, pin, 0, expiry=50, observation=value))
        ledger.monitor.enable()
        ledger.append(sign(self.keys, "challenge", "issue", raw, 1, expiry=3, reason="disputed"))
        clock.tick = 3
        queue = desk.queue()
        self.assertNotIn("note@1", queue)
        self.assertEqual([d["path"]["route"] for d in queue["join@1"]["obligations"]],
                         [["join@1", "left@1", "leaf@1"], ["join@1", "right@1", "leaf@1"]])
        self.assertEqual(desk.minimum_evidence()["joint"]["plans"], [[recheck.wire()]])
        ledger.append(sign(self.keys, "support", "actual", recheck, 3, expiry=5, observation="second"))
        for name in ["leaf@1", "left@1", "right@1", "join@1"]:
            desk.resolve(approve(self.keys, desk.queue()[name]))
        self.assertFalse(desk.queue())
        clock.tick = 5
        self.assertEqual(set(desk.queue()), set(queue))
        self.assertEqual(desk.minimum_evidence()["joint"]["status"], "infeasible")

    def test_second_failure_does_not_erase_first(self):
        ex = Example(self.db, "prior-use", self.public)
        ex.start(self.keys)
        first = ex.desk.queue()[ex.middle]
        ex.supply(self.keys, first["obligations"][0]["options"][0])
        ex.second(self.keys)
        ex.clock.tick = 16
        second = ex.desk.queue()[ex.middle]
        self.assertEqual(len(second["obligations"]), 2)
        self.assertEqual(second["followUp"][0]["alternatives"][0]["state"], "predates-review")
        self.assertEqual(second["pending"], ["context@1"])
        with self.assertRaisesRegex(ValueError, "stale"):
            ex.desk.resolve(approve(self.keys, first))

    def test_foreign_and_colliding_records(self):
        ex = Example(self.db, "research", self.public)
        pin = ex.primary
        with self.assertRaisesRegex(ValueError, "foreign"):
            ReviewDesk.from_graph(ex.ledger, self.public["reviewer"],
                                  [replace(pin, scope=replace(pin.scope, subject="other"))])
        with self.assertRaisesRegex(ValueError, "conflicting"):
            ReviewDesk.from_graph(ex.ledger, self.public["reviewer"], [replace(pin, artifact=digest(b"swap"))])

    def test_concurrent_loss_preserves_both_obligations(self):
        ex = Example(self.db, "research", self.public)
        ex.start(self.keys)
        ex.clock.tick = 15
        plan = ex.desk.minimum_evidence()["joint"]
        for pin in plan["plans"][0]:
            ex.supply(self.keys, pin, expiry=17)
        for name in plan["order"]:
            ex.desk.resolve(approve(self.keys, ex.desk.queue()[name]))
        ex.ledger.append(sign(self.keys, "challenge", "method-notice", ex.secondary, 17,
                              expiry=18, reason="audit"))
        ex.clock.tick = 17
        duties = ex.desk.queue()[ex.middle]["obligations"]
        self.assertEqual({d["path"]["group"][0]["predicate"] for d in duties}, {"patient-result", "method"})


if __name__ == "__main__":
    unittest.main()
