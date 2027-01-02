"""Signed, offline AL-03 replay. Compare every published generation with a separate tree search."""
from dataclasses import replace
from pathlib import Path
import sqlite3
import shutil
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import Mock, patch

from proof_impact import CHANGE, LAW, PROJECT, ProofIndex
from records import digest, write
from revalidation import Pin
from selective_policy import Selector, SelectivePolicy
import test_arguments as fixtures

REPORT = {}


def fixture_policy(f, source):
    return SelectivePolicy(f.scope, f.claims, selectors=(
        Selector(f.target, "objection"), Selector(f.target, "additional-review", "uncertain@1"),
        Selector("uncertain@1", "cycle-only")),
        proofs=ProofIndex.read(source, f.name), **f.options)


class Selective(unittest.TestCase):
    def setup_case(self, profile, database=None):
        f = fixtures.Study()
        self.addCleanup(f.doCleanups)
        f.setup_profile(profile)
        folder = TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        db = database or str(Path(folder.name) / "review.sqlite")
        self.addCleanup(lambda: f.db.close())
        self.db_path = db
        f.policy = fixture_policy(f, SOURCE)
        f.db = sqlite3.connect(db)
        f.ledger = f.open()
        for p in [*f.fixed, f.mapping, f.coverage, f.review, f.backup, f.confirm]:
            f.put(p)
        f.put(f.primary, expiry=20)
        state = f.ledger.monitor.enable()
        self.assertTrue(state["ready"][f.target])
        return f

    def reopen(self, f):
        f.db.close()
        f.db = sqlite3.connect(self.db_path)
        f.ledger = f.open()
        return f.ledger.monitor

    def signal(self, f, predicate, source, start, expiry):
        text = f"{predicate} in {f.name}"
        pin = Pin(f.scope, predicate, source, 1, digest(text.encode()))
        f.values[pin] = text
        return f.packet(pin, start=start, expiry=expiry)

    def reference(self, f, history):
        events = f.ledger._events()
        tracked = {}
        for b in history:
            tracked.update(b["assessments"])
            prefix = events[:b["sequence"]]
            rules = {c.name: c for c in f.claims}
            # Interpret the scenario directly. No reverse index, expansion or cached answers.
            flags = set()
            for event in prefix:
                if event["start"] <= b["tick"] < event["expiry"]:
                    flags.add(event["pin"]["predicate"])
            if "additional-review" in flags:
                c = rules[f.target]
                rules[f.target] = replace(c, arguments=tuple(
                    replace(a, parents=(*a.parents, "uncertain@1")) for a in c.arguments))
            if "objection" in flags:
                c = rules[f.target]
                pin = next(p for p in f.values if p.predicate == "objection")
                rules[f.target] = replace(c, defeaters=(*c.defeaters, pin))
            full = fixtures.oracle(rules, prefix, b["tick"])
            for name, (_, routes, limited, ready) in full.items():
                self.assertEqual(tracked[name]["routes"], routes)
                self.assertEqual(tracked[name]["conditional"], limited)
                if "unmapped" in flags or (CHANGE in flags and name in (f.target, "packet@1", "return@1")):
                    ready = False
                self.assertEqual(b["ready"][name], ready, (b["number"], name))
                self.assertEqual(tracked[name]["ready"], ready)
                self.assertEqual(tracked[name]["action"], "hold")

    def exercise(self, profile):
        f = self.setup_case(profile)
        ledger, watch = f.ledger, f.ledger.monitor
        keys = sorted([f.target, "packet@1", "return@1"])
        old = ledger.inspect(f.target, f.clock)
        accepted = ledger.commit("first", old)
        objection = self.signal(f, "objection", "new-source", 9, 14)
        restriction = self.signal(f, "additional-review", "policy", 22, 25)
        with patch.object(ledger, "_evaluate", side_effect=AssertionError("evaluation under append lock")):
            seq = ledger.append(objection)
            self.assertEqual(ledger.append(objection), seq)
        self.assertEqual(watch.latest()["pending"], 1)
        with self.assertRaisesRegex(ValueError, "fenced"):
            ledger.commit("late", old)
        self.assertFalse(any(watch.latest()["ready"].values()))

        # A second connection accepts another change while this worker is outside its lock.
        run = ledger._evaluate

        def concurrent(*args):
            db = f.db
            try:
                f.db = sqlite3.connect(self.db_path)
                f.open().append(restriction)
            finally:
                f.db.close()
                f.db = db
            return run(*args)

        with patch.object(ledger, "_evaluate", side_effect=concurrent):
            self.assertEqual(watch.step(), "STALE")
        self.assertEqual(watch.latest()["pending"], 2)
        self.assertIsNotNone(watch._take(1))  # lost worker
        watch = self.reopen(f)
        self.assertIsNone(watch.step())
        f.clock = 11
        with patch.object(f.ledger, "_evaluate", side_effect=RuntimeError("checker unavailable")):
            with self.assertRaisesRegex(RuntimeError, "unavailable"):
                watch.step()
        self.assertEqual(watch.latest()["pending"], 2)
        self.assertEqual(watch.step(), "PUBLISHED")
        self.assertEqual(watch.latest()["reopened"], keys)
        self.assertTrue(watch.latest()["fenced"])
        self.assertEqual(watch.step(), "PUBLISHED")
        self.assertEqual(watch.latest()["pending"], 0)
        self.assertFalse(watch.latest()["ready"][f.target])

        # Missing timer delivery. A new use must enqueue the deadline before returning.
        f.clock = 14
        with self.assertRaisesRegex(ValueError, "fenced"):
            f.ledger.commit("timer", old)
        self.assertEqual(watch.latest()["pending"], 1)
        self.assertEqual(watch.enable()["becameReady"], keys)
        renewed = f.ledger.inspect(f.target, f.clock)
        f.ledger.commit("renewed", renewed)
        f.clock = 20
        expiry = watch.enable()
        self.assertTrue(expiry["ready"][f.target])
        self.assertEqual(expiry["supportChanged"], keys)
        self.assertNotIn("context@1", expiry["rechecked"])

        # Catch up both edges after a restart. The final verdict alone hides the interruption.
        f.clock = 25
        watch = self.reopen(f)
        restored = watch.enable()
        self.assertEqual(restored["becameReady"], keys)
        with self.assertRaisesRegex(ValueError, "stale"):
            f.ledger.commit("stale", renewed)
        self.assertEqual(f.ledger.replay("first"), accepted)
        self.assertEqual(restored["impact"]["return@1"][0]["path"], [f.target, "packet@1", "return@1"])

        f.clock = 26
        f.ledger.append(self.signal(f, CHANGE, LAW + "required", 26, 90))
        invalidated = watch.enable()
        self.assertEqual(invalidated["reopened"], keys)
        self.assertTrue(invalidated["ready"]["context@1"])
        plan = invalidated["artifacts"]
        self.assertIn(LAW + "original_safe", plan["proofs"])
        self.assertIn("Assurance.Arguments.ready_grounded", plan["preserved"])
        self.assertTrue(plan["counterexamples"] and plan["correspondence"])
        f.clock = 27
        f.ledger.append(self.signal(f, "unmapped", "new-adapter", 27, 90))
        widened = watch.enable()
        self.assertFalse(any(widened["ready"].values()))
        self.assertEqual(widened["rechecked"], sorted(f.policy.rules))
        self.assertEqual(f.ledger.replay("first"), accepted)
        history = watch.audit()
        self.reference(f, history)
        self.assertEqual([b["tick"] for b in history], [10, 10, 10, 14, 20, 22, 25, 26, 27])
        self.assertEqual(history[5]["reopened"], keys)
        counts = dict(f.db.execute("SELECT outcome,count(*) FROM evidence_attempt GROUP BY outcome"))
        self.assertEqual(counts, dict(STALE=1, LEASE_EXPIRED=1, FAILED=1, PUBLISHED=8))
        self.assertEqual(f.db.execute("SELECT count(*) FROM evidence_outbox").fetchone()[0], 16)
        self.assertEqual(f.db.execute("SELECT count(*) FROM evidence_receipt").fetchone()[0], 2)
        REPORT[profile] = dict(attempts=counts, impact=plan, fullChecks=len(f.claims)*len(history),
                               selectiveChecks=sum(len(b["rechecked"]) for b in history),
                               timeline=[{k: b[k] for k in ("number", "tick", "rechecked", "reopened",
                                                           "becameReady", "supportChanged", "impact")}
                                         for b in history])
        print(profile, "replayed", len(history), "generations", counts, flush=True)
        with f.db:
            f.db.execute("UPDATE evidence_outbox SET body=? WHERE number=1", (b"{}",))
        with self.assertRaisesRegex(ValueError, "outbox"):
            watch.audit()

    def test_research(self):
        self.exercise("research")

    def test_prior_use(self):
        self.exercise("prior-use")

    def test_change_before_publication_and_retry_bound(self):
        f = self.setup_case("research")
        w = f.ledger.monitor
        f.ledger.append(self.signal(f, "objection", "extra", 8, 15))
        evaluate = f.ledger._evaluate

        def slow(*args):
            value = evaluate(*args)
            f.clock = 15
            return value

        with patch.object(f.ledger, "_evaluate", side_effect=slow):
            self.assertEqual(w.step(), "STALE")
        self.assertEqual(w.latest()["pending"], 2)
        with patch.object(f.ledger, "_evaluate", side_effect=RuntimeError("unavailable")):
            for _ in range(w.max_failures):
                with self.assertRaises(RuntimeError):
                    w.step()
        with self.assertRaisesRegex(ValueError, "budget exhausted"):
            self.reopen(f).step()
        self.assertFalse(any(f.ledger.monitor.latest()["ready"].values()))

    def test_receipt_drift_and_edge_removal(self):
        f = self.setup_case("prior-use")
        index = f.policy.proofs
        with TemporaryDirectory() as folder:
            root = Path(folder)
            for name, _ in index.inputs:
                (root / name).parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(PROJECT / name, root / name)
            self.assertEqual(index.drift(root), [])
            (root / "ArgumentGate.lean").write_bytes(b"changed")
            changed = index.drift(root)
            self.assertEqual(changed, ["ArgumentGate.lean"])
            ticket = f.ledger.inspect(f.target, f.clock)
            with patch.object(ProofIndex, "drift", return_value=changed):
                self.assertTrue(f.ledger.monitor.latest()["fenced"])
                with self.assertRaisesRegex(ValueError, "stale proof"):
                    f.ledger.commit("changed", ticket)
        restriction = self.signal(f, "additional-review", "policy", 11, 12)
        f.ledger.append(restriction)
        events = f.ledger._events()
        # The extra selector only seeds the cyclic parent. Its edge to the target
        # occurs in exactly one of the two snapshots.
        f.ledger.append(self.signal(f, "cycle-only", "audit", 11, 12))
        cyclic = f.ledger._events()[-1]
        before, _ = f.policy.expand(events, 11)
        after, _ = f.policy.expand(events, 12)
        self.assertIn(f.target, before.parents["uncertain@1"])
        self.assertNotIn(f.target, after.parents["uncertain@1"])
        for lo, hi in [(11, 12), (10, 11)]:
            paths = f.policy.impact(events, lo, events, hi, [cyclic])
            self.assertEqual(paths[f.target][0]["path"], ["uncertain@1", f.target])
        self.assertNotIn(f.target, f.policy.impact(events, 12, events, 13, [cyclic]))
        self.assertEqual(f.ledger.changes((len(events), 11), (len(events), 12))["restored"],
                         sorted([f.target, "packet@1", "return@1"]))

    def test_poll_retries_and_preserves_expiry(self):
        f = self.setup_case("prior-use")
        watch = f.ledger.monitor
        f.ledger.append(self.signal(f, "objection", "new-source", 10, 13))
        evaluate = f.ledger._evaluate
        attempts = []

        def flaky(*args):
            attempts.append(args[1])
            if len(attempts) == 1:
                raise OSError("checker unavailable")
            return evaluate(*args)

        stop = Mock()
        stop.wait.side_effect = [False, True]
        with patch.object(f.ledger, "_evaluate", side_effect=flaky):
            watch.run(stop)
        self.assertEqual(attempts, [10, 10])
        self.assertFalse(watch.latest()["ready"][f.target])
        f.clock = 13
        self.assertTrue(watch.enable()["ready"][f.target])
        self.assertEqual(len(watch.audit()), 3)


if __name__ == "__main__":
    SOURCE = Path(sys.argv.pop(1))
    destination = Path(sys.argv.pop(1))
    if not unittest.main(exit=False).result.wasSuccessful():
        raise SystemExit(1)
    write(destination, REPORT)
