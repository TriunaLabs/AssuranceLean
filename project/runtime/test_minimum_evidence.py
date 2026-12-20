"""Planner integration checks, including an independent subset oracle using the existing review gate."""
from itertools import combinations
import sqlite3
import unittest

from demo_automatic_revalidation import DemoClock
from demo_resolution import Example, approve, credentials
from minimum_evidence import search
from records import encode


def reference(desk, result):
    """Compare with exhaustive, cardinality-ordered calls to the pre-existing closure checker."""
    problem = result["problem"]
    pool = result["candidates"]
    for size in range(len(pool) + 1):
        options = list(combinations(pool, size))
        queries = {}
        for i, addition in enumerate(options):
            tick = problem["atTime"]
            facts = problem["facts"] + [dict(pin=p, seq=problem["cutoff"] + j,
                                            kind="support", start=tick, expiry=tick + 1)
                                        for j, p in enumerate(addition, 1)]
            for goal in problem["goals"]:
                queries[i, goal["name"]] = dict(opened=goal["opened"], cutoff=len(facts), atTime=tick,
                                                facts=facts, original=goal["original"], remedy=goal["remedy"],
                                                pending=[], approved=False)
        answers = desk._lean(queries)
        valid = [xs for i, xs in enumerate(options)
                 if all(answers[i, goal["name"]]["eligible"] for goal in problem["goals"])]
        if valid:
            return {encode(xs) for xs in valid}
    return set()


class Controls(unittest.TestCase):
    def setUp(self):
        self.db = sqlite3.connect(":memory:")
        self.addCleanup(self.db.close)
        self.keys, self.public = credentials()

    def start(self, name):
        self.ex = Example(self.db, name, self.public, DemoClock(12))
        self.ex.start(self.keys)
        self.mid, self.final, self.alt = self.ex.rules
        self.desk = self.ex.desk

    def test_original_gate_agrees_on_all_ties(self):
        for name in ("research", "prior-use"):
            with self.subTest(name=name):
                self.start(name)
                self.ex.clock.tick = 15
                before = self.ex.ledger.checkpoint()
                result = self.desk.minimum_evidence()
                for answer in result["decisions"].values():
                    self.assertEqual(reference(self.desk, answer), set(map(encode, answer["plans"])))
                self.assertEqual(result["decisions"][self.final]["order"], [self.mid, self.final])
                self.assertEqual(result["decisions"][self.final]["minimum"], 2)
                self.assertEqual(len(result["decisions"][self.final]["plans"]), 4)
                self.assertEqual(result["joint"]["minimum"], 3)
                self.assertEqual(len(result["joint"]["plans"]), 8)
                self.assertEqual(before, self.ex.ledger.checkpoint())
                self.assertEqual(len(self.desk.queue()), 3)

    def test_no_solution_budget_and_empty_plan_are_distinct(self):
        self.start("research")
        self.assertEqual(self.desk.minimum_evidence(budget=1)["joint"]["status"], "budget-exceeded")
        result = self.desk.minimum_evidence()["joint"]
        self.assertEqual(result["status"], "infeasible")
        self.assertIsNone(result["minimum"])
        self.ex.clock.tick = 15
        self.ex.observe(self.keys, self.ex.extra[self.mid][0])
        plan = self.desk.minimum_evidence(joint=False)
        self.assertIsNone(plan["joint"])
        self.assertEqual(plan["decisions"][self.mid]["plans"], [[]])
        self.assertEqual(plan["decisions"][self.final]["minimum"], 1)
        self.assertIn(self.mid, self.desk.queue()[self.final]["pending"])
        self.desk.resolve(approve(self.keys, self.desk.queue()[self.mid]))
        result = self.desk.minimum_evidence()
        self.assertNotIn(self.mid, result["decisions"])
        self.assertEqual(result["decisions"][self.final]["order"], [self.final])

    def test_shared_renewal_and_immutable_revisions(self):
        self.start("prior-use")
        self.ex.clock.tick = 15
        for name in self.ex.rules:
            self.ex.observe(self.keys, self.ex.extra[name][0])
            self.desk.resolve(approve(self.keys, self.desk.queue()[name]))
        self.assertEqual(self.desk.minimum_evidence()["decisions"], {})
        self.ex.clock.tick = 20
        result = self.desk.minimum_evidence()
        self.assertEqual(set(result["decisions"]), {self.mid, self.final})
        self.assertEqual(result["decisions"][self.mid]["minimum"], 2)
        self.assertEqual(result["decisions"][self.final]["minimum"], 3)
        self.assertEqual(result["joint"]["minimum"], 3)
        self.assertTrue(all(p["revision"] == 2 for p in result["joint"]["candidates"]))
        self.assertEqual(reference(self.desk, result["joint"]), set(map(encode, result["joint"]["plans"])))

    def test_alternative_cover_beats_locally_minimal_pair(self):
        self.start("research")
        self.ex.clock.tick = 15
        problem = self.desk.minimum_evidence(joint=False)["decisions"][self.mid]["problem"]
        a, b = problem["goals"][0]["remedy"][0]
        c = dict(a, source="alternative")
        problem["goals"][0]["remedy"] = [[a, b], [b, c]]
        answer, = search([problem], 16)
        self.assertEqual(answer["plans"], [[b]])


if __name__ == "__main__":
    unittest.main()
