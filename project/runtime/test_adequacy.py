"""Host contract tests. Stub proof records exercise reporting only. Native tests check the actual proofs."""
from copy import deepcopy
import unittest

from adequacy import Scope, assess, decision_maps, guarded_candidates, observation_diff


def record(name):
    return dict(name=name, statementSha256="a" * 64, axioms=[])


def model(name, outputs):
    return dict(name=name, observations=outputs, proofs=[record("evidence")])


class SearchTests(unittest.TestCase):
    def setUp(self):
        self.cases = ["recorded", "missing"]
        self.scopes = [Scope("complete", lambda x: x == "recorded"), Scope("open", lambda x: x != "recorded")]
        self.base = model("reference", [True, False])
        self.other = model("alternative", [True, True])
        self.calls = []

    def confirm(self, impl, x, a, b):
        self.calls.append((impl["name"], x))
        return dict(value=a), dict(value=b)

    def study(self, **override):
        args = dict(cases=self.cases, scopes=self.scopes, baseline=self.base, candidates=[self.other],
                    certify=self.confirm, requirements=["evidence"], allowed_axioms=set())
        return assess(**(args | override))

    def test_scopes_and_witness(self):
        result = self.study()
        self.assertEqual(result["feasibleWitness"], "reference")
        self.assertEqual(result["scopes"]["complete"]["status"], "boundedAgreement")
        self.assertEqual(result["scopes"]["open"]["status"], "checkedDisagreement")
        self.assertEqual(self.calls, [("alternative", "missing")])

    def test_empty_and_incomplete(self):
        for args in [dict(baseline=None), dict(candidates=[]), dict(unresolved=["timeout"]),
                     dict(cases=[], baseline=model("reference", []), candidates=[model("empty", [])])]:
            result = self.study(**args)
            self.assertEqual(result["scopes"]["complete"]["status"], "unresolved")

    def test_agreement_needs_feasibility_and_a_domain(self):
        domains = [Scope("all", lambda _: True, record("unique"))]
        self.assertEqual(self.study(scopes=domains, candidates=[])["scopes"]["all"]["status"], "provedAgreement")
        self.assertEqual(self.study(scopes=domains, baseline=None)["scopes"]["all"]["status"], "unresolved")
        with self.assertRaisesRegex(ValueError, "contradicts"):
            self.study(scopes=domains)

    def test_no_cross_revision_or_unchecked_implementation(self):
        for change in [dict(name="other"), dict(statementSha256="b" * 64), dict(axioms=["sorryAx"])]:
            changed = deepcopy(self.other)
            changed["proofs"][0].update(change)
            with self.assertRaises(ValueError):
                self.study(candidates=[changed])
        self.assertEqual(self.calls, [])

    def test_incomplete_comparisons(self):
        with self.assertRaisesRegex(ValueError, "unclassified"):
            self.study(scopes=self.scopes[:1])
        with self.assertRaisesRegex(ValueError, "overlapping"):
            self.study(scopes=self.scopes + [Scope("all", lambda _: True)])
        with self.assertRaisesRegex(ValueError, "missing witness"):
            self.study(certify=lambda *_: (None, None))
        with self.assertRaisesRegex(ValueError, "incomplete"):
            observation_diff(self.cases, [1], [2], None)
        with self.assertRaisesRegex(ValueError, "Boolean"):
            self.study(scopes=[Scope("invalid", lambda _: "false")])

    def test_typed_observations(self):
        result = observation_diff(["a"], [{"score": [True]}], [{"score": [1]}],
                                  lambda _, a, b: (a, b))
        self.assertEqual(result["differences"], 1)
        with self.assertRaisesRegex(ValueError, "nonfinite"):
            observation_diff(["a"], [float("nan")], [0], None)

    def test_generated_table(self):
        # A synthetic second alphabet, unrelated to payment decisions.
        labels = ["withhold", "review"]
        self.assertEqual(len(list(decision_maps(labels))), 4)
        candidates, rejected, duplicates = guarded_candidates(
            labels, self.cases, ["review", "withhold"], [{"enabled": True}, {"enabled": False}],
            ["enabled"], lambda x, *_: "positive-control" if x == "recorded" else None)
        self.assertEqual(len(candidates) + len(rejected) + len(duplicates), 6)
        self.assertEqual([c["changes"] for c in candidates], [(1,)])
        self.assertTrue(all(c["obligation"] == "positive-control" for c in rejected))
        with self.assertRaisesRegex(ValueError, "Boolean"):
            guarded_candidates(labels, ["a"], ["review"], [{"enabled": "false"}], ["enabled"], None)


if __name__ == "__main__":
    unittest.main()
