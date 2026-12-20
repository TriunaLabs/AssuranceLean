"""Worker, journal and decision transition controls. Run with the native gate built."""
from concurrent.futures import ThreadPoolExecutor
from dataclasses import replace
from pathlib import Path
import sqlite3
from tempfile import TemporaryDirectory
from threading import Event
import time
import unittest
from unittest.mock import patch

from securesystemslib.signer import CryptoSigner

from demo_automatic_revalidation import DemoClock, baseline, connect, open_ledger
from demo_revalidation import profile, sign
from revalidation import Ledger, Policy, ROLES, Rule


class AutomaticControls(unittest.TestCase):
    def setUp(self):
        self.keys = {role: CryptoSigner.generate_ed25519() for role in ROLES.values()}
        self.roots = {"keys": {role: dict(id=k.public_key.keyid, key=k.public_key.to_dict())
                               for role, k in self.keys.items()}}
        self.clock = DemoClock(12)
        self.db = sqlite3.connect(":memory:")
        self.addCleanup(self.db.close)

    def ready(self, name="research"):
        self.name = name
        self.ledger = open_ledger(self.db, name, self.roots, self.clock)
        self.watch = self.ledger.monitor
        baseline(self.ledger, self.keys, name)
        self.policy, self.values, _, self.pin, self.backup, self.new, _, final, mid = profile(name)
        self.rule = final + "@1"
        self.pair = sorted([self.rule, mid + "@1"])

    def challenge(self, start=13, expiry=15, pin=None):
        return sign(self.keys, "challenge", "issue", pin or self.pin, start, expiry=expiry, reason="audit")

    def test_restart_catches_short_conflict_and_expiry(self):
        self.ready()
        self.ledger.append(self.challenge())
        self.assertEqual(self.watch.latest()["open"], [])
        self.clock.tick = 21
        self.assertTrue(self.watch.latest()["overdue"])
        restart = open_ledger(self.db, self.name, self.roots, self.clock).monitor
        restart.enable()
        self.watch.enable()
        history = restart.audit()
        self.assertEqual([b["tick"] for b in history], [12, 12, 13, 15, 20])
        self.assertEqual(history[2]["reopened"], sorted(self.pair + ["alternative@1"]))
        self.assertEqual(history[3]["becameReady"], history[2]["reopened"])
        self.assertEqual(history[4]["open"], self.pair)
        self.assertFalse(self.watch.latest()["overdue"])

    def test_arrival_catches_up_before_processing_new_revision(self):
        self.ready("prior-use")
        self.clock.tick = 21
        self.ledger.append(sign(self.keys, "observe", "new", self.new, 18,
                                expiry=40, observation=self.values[self.new]))
        base, expired, revised = self.watch.audit()
        self.assertEqual(expired["sequence"], base["sequence"])
        self.assertEqual(expired["tick"], 20)
        self.assertEqual(expired["reopened"], self.pair)
        self.assertEqual(revised["open"], self.pair)
        self.assertEqual(revised["becameReady"], [n.replace("@1", "@2") for n in self.pair])

    def test_coincident_boundaries_and_supersession(self):
        self.ready()
        self.ledger.append(sign(self.keys, "observe", "new", self.new, 18,
                                expiry=40, observation=self.values[self.new]))
        self.ledger.append(sign(self.keys, "retire", "retire", self.pin, 18,
                                replacement=self.new.wire(), reason="corrected record"))
        self.clock.tick = 18
        batch = self.watch.enable()
        self.assertEqual([c["id"] for c in batch["causes"]], ["new", "retire"])
        self.assertEqual(batch["reopened"], self.pair)
        self.assertEqual(batch["becameReady"], [n.replace("@1", "@2") for n in self.pair])
        self.clock.tick = 20
        self.assertEqual(self.watch.enable()["reopened"], [])
        self.assertEqual(len(self.watch.audit()), 5)

    def test_unrelated_evidence_and_failed_transaction(self):
        self.ready("prior-use")
        unrelated = replace(self.pin, source="other")
        self.ledger.append(self.challenge(pin=unrelated))
        self.assertEqual(self.watch.latest()["rechecked"], [])
        prior = self.ledger.checkpoint()
        packet = sign(self.keys, "challenge", "real", self.pin, 11, expiry=19, reason="audit")
        with patch.object(self.ledger, "_evaluate", side_effect=RuntimeError("gate offline")):
            with self.assertRaisesRegex(RuntimeError, "gate offline"):
                self.ledger.append(packet)
        self.assertEqual(self.ledger.checkpoint(), prior)
        self.assertEqual(self.watch.latest()["number"], 1)
        self.ledger.append(packet)
        self.assertEqual(len(self.watch.audit()[-1]["open"]), 3)

    def test_watch_clock_and_stale_receipts(self):
        self.ready()
        ticket = self.ledger.inspect(self.rule, 12)
        self.ledger.commit("retry", ticket)
        self.clock.tick = 20
        with self.assertRaisesRegex(ValueError, "watch clock"):
            self.ledger.commit("new", ticket, 12)
        with self.assertRaisesRegex(ValueError, "stale"):
            self.ledger.commit("new", ticket)
        self.assertEqual(self.ledger.commit("retry", ticket)["tick"], 12)
        self.watch.enable()
        self.clock.tick = 19
        with self.assertRaisesRegex(ValueError, "backwards"):
            self.watch.enable()
        other = Ledger(self.db, self.policy, self.roots)
        with self.assertRaisesRegex(ValueError, "clock mismatch"):
            other.append(self.challenge())
        self.assertEqual(len(self.watch.audit()), 2)

    def test_detect_corrupt_batch_and_lost_cursor(self):
        self.ready()
        self.ledger.append(self.challenge())
        with self.db:
            self.db.execute("UPDATE evidence_batch SET body=replace(CAST(body AS TEXT),"
                            "'baseline','falsified') WHERE number=0")
        with self.assertRaisesRegex(ValueError, "full replay"):
            self.watch.audit()
        with self.db:
            self.db.execute("DELETE FROM evidence_watch")
        with self.assertRaisesRegex(ValueError, "missing watch"):
            self.watch.enable()

    def test_wall_clock_workers_compete_for_one_deadline(self):
        pin = profile("research")[3]
        policy = Policy(pin.scope, [Rule("review@1", ((pin,),))], observers=("observer",))
        stop = Event()

        def run_worker():
            with connect(path) as connection:
                Ledger(connection, policy, self.roots).monitor.run(stop, poll_seconds=0.1)

        with TemporaryDirectory() as folder, ThreadPoolExecutor(max_workers=2) as pool:
            path = Path(folder) / "worker.sqlite"
            with connect(path) as db:
                ledger = Ledger(db, policy, self.roots)
                expiry = int(time.time()) + 4
                ledger.append(sign(self.keys, "observe", "observation", pin, 0, expiry=expiry,
                                   observation=profile("research")[1][pin]))
                self.assertTrue(ledger.monitor.enable()["ready"]["review@1"])
                jobs = [pool.submit(run_worker) for _ in range(2)]
                try:
                    timeout = time.monotonic() + 20
                    while ledger.monitor.latest()["number"] == 0:
                        self.assertLess(time.monotonic(), timeout)
                        stop.wait(0.05)
                finally:
                    stop.set()
                    for job in jobs:
                        job.result()
                _, batch = ledger.monitor.audit()
                self.assertEqual(batch["tick"], expiry)
                self.assertEqual(batch["open"], ["review@1"])
                self.assertIsNone(batch["nextDue"])


if __name__ == "__main__":
    unittest.main()
