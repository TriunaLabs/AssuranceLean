"""Offline, synthetic AL-04 scenarios. A fixture signer is never a runtime authority."""
from concurrent.futures import ThreadPoolExecutor
from dataclasses import replace
from itertools import product
import json
from pathlib import Path
import sqlite3
import sys
from threading import Barrier
import unittest
from unittest.mock import patch

from securesystemslib.dsse import Envelope
from securesystemslib.signer import CryptoSigner

import guarded_review as gr
from guarded_review import APPROVE, OBSERVE, Guard, Policy, Context, binding
from records import digest, encode
import test_selective as fixtures

PROFILES = ("research", "prior-use")
TRACE = []


def oracle(phase, i):
    """Independent ordered interpretation, also used for the replay CLI."""
    reason = None
    w = i["window"]
    if phase not in ("proposed", "reserved") or not i["unique"]:
        reason = "CONFLICT"
    if phase in ("proposed", "reserved"):
        if i["grant"] != i["requested"]:
            reason = "SCOPE_MISMATCH"
        elif i["approvedPolicy"] != i["policy"]:
            reason = "POLICY_CHANGED"
        elif not i["fresh"] or i["snapshot"] != i["current"]:
            reason = "STALE_SNAPSHOT"
        elif not w["start"] <= i["now"] < w["expiry"]:
            reason = "EXPIRED"
        elif not (i["independent"] and i["objectiveAccepted"]):
            reason = "REVIEW_REQUIRED"
        elif not (i["capable"] and i["covered"]):
            reason = "COVERAGE_UNKNOWN"
        elif not i["ready"]:
            reason = "UNGROUNDED"
        elif not i["running"]:
            reason = "STOPPED"
        elif i["unique"] and (not i["available"]["requests"] or i["size"] > i["available"]["bytes"]):
            reason = "BUDGET_EXHAUSTED"
    deliver = phase == "reserved" and reason is None
    if phase == "reserved":
        phase = "dispatched" if deliver else "superseded"
    elif phase == "proposed" and reason is None:
        phase = "reserved"
    return dict(phase=phase, deliver=deliver, reason=reason,
                debit=dict(requests=int(deliver), bytes=i["size"] if deliver else 0))


class Staging(unittest.TestCase):
    def setup_case(self, name, **options):
        f = fixtures.Selective.setup_case(self, name)
        self.f = f
        self.keys = {r: CryptoSigner.generate_ed25519() for r in ("authority", "issuer", "ci", "service")}
        self.roots = {"keys": {r: dict(id=k.public_key.keyid, key=k.public_key.to_dict())
                               for r, k in self.keys.items()}}
        self.policy = replace(Policy("instance-1", "worker", "operator", 2, 2048, 10,
                                     (("a", "b"), ("c", "d"), ("e", "f")), True, True, True), **options)
        self.worker = self.guard()
        self.admin = self.guard("operator")
        self.admin.install()

    def guard(self, actor="worker", ledger=None, policy=None):
        ledger = ledger or self.f.ledger
        return Guard(ledger, policy or self.policy, self.roots, Context(ledger.scope, actor))

    def sign(self, obj, role, media=APPROVE):
        env = Envelope(encode(obj), media, {})
        env.sign(self.keys[role])
        return env.to_dict()

    def proposal(self, op="task-a", nonce="nonce-a", **changes):
        s = self.worker.snapshot()
        payload = self.worker.payload(s["snapshot"])
        grant = binding(self.worker.scope, "worker", self.f.target, self.worker.recipient, op, nonce, payload)
        grant.update(changes)
        g = dict(schema="stage-review/1", grant=grant, policy=s["policy"], snapshot=s["snapshot"],
                 window=dict(start=self.f.clock, expiry=self.f.clock+8))
        self.g = g
        return self.approve(g), op, nonce, payload

    def approve(self, g):
        return encode({r: self.sign(g, r) for r in ("issuer", "authority")})

    def rows(self):
        return self.f.db.execute("SELECT count(*) FROM review_inbox").fetchone()[0]

    def test_profiles(self):
        for profile in PROFILES:
            with self.subTest(profile=profile):
                self.setup_case(profile)
                a = self.proposal()
                self.assertEqual(self.worker.preview(*a)["phase"], "reserved")
                self.assertEqual(self.worker.events()[0], [])
                self.assertEqual(self.worker.reserve(*a)["phase"], "reserved")
                self.assertEqual(self.rows(), 0)
                with self.assertRaisesRegex(ValueError, "SCOPE_MISMATCH"):
                    self.worker.consume(a[1], a[2], b"{}")
                with self.assertRaisesRegex(ValueError, "SCOPE_MISMATCH"):
                    self.worker.consume(a[1], "other", a[3])
                # Inject a fault after insertion, before the debit is durable.
                with patch.object(self.worker, "_record", side_effect=OSError("fault")):
                    with self.assertRaises(OSError):
                        self.worker.consume(*a[1:])
                self.assertEqual(self.rows(), 0)
                self.assertEqual(self.worker.explain(a[1])["phase"], "reserved")
                # Commit succeeds but the worker loses the response.
                self.worker.consume(*a[1:])
                fixtures.Selective.reopen(self, self.f)
                self.worker, self.admin = self.guard(), self.guard("operator")
                self.assertEqual(self.rows(), 1)
                decision = self.worker.explain(a[1])
                self.assertIsNone(decision["received"])
                with self.assertRaisesRegex(ValueError, "CONFLICT"):
                    self.worker.consume(*a[1:])
                self.assertEqual(self.worker.reserve(*a)["reason"], "CONFLICT")
                obs = dict(schema="stage-observation/1", operation=a[1], scope=self.worker.scope,
                           dispatch=decision["event"], payload=digest(a[3]), received=True)
                for wrong in (dict(dispatch="other"), dict(operation="other"), dict(payload="other")):
                    with self.assertRaisesRegex(ValueError, "CONFLICT"):
                        self.admin.reconcile(encode(self.sign(dict(obs, **wrong), "ci", OBSERVE)))
                receipt = encode(self.sign(obs, "ci", OBSERVE))
                self.assertEqual(self.admin.reconcile(receipt), "observed")
                with self.assertRaisesRegex(ValueError, "CONFLICT"):
                    self.admin.reconcile(receipt)
                self.assertEqual(self.rows(), 1)
                self.assertTrue(self.worker.explain(a[1])["received"])
                b = self.proposal("task-b", "nonce-b")
                self.assertEqual(self.worker.reserve(*b)["phase"], "reserved")
                head = self.worker.snapshot()["snapshot"]["head"]
                raw = encode(self.f.packet(self.f.veto))
                with self.assertRaisesRegex(ValueError, "STALE_SNAPSHOT"):
                    self.admin.changes(raw, "0"*64)
                self.admin.changes(raw, head)
                self.assertEqual(self.worker.consume(*b[1:])["reason"], "STALE_SNAPSHOT")
                stamp = self.admin.snapshot()["snapshot"]
                result = self.admin.revalidate(stamp, "run-1")
                self.assertFalse(result["ready"])
                self.assertEqual(self.admin.revalidate(stamp, "run-1"), result)
                self.assertFalse(self.worker.explain(a[1])["sameSnapshot"])
                self.assertTrue(self.worker.snapshot(as_known=result["sequence"]-1, effective_at=10)["ready"])
                self.assertEqual(self.worker.reserve(*self.proposal("task-c", "nonce-c"))["reason"], "UNGROUNDED")
                self.assertEqual(self.rows(), 1)
                page, cursor = self.admin.events(limit=2)
                tail, end = self.admin.events(cursor)
                self.assertEqual(page+tail, self.admin.events()[0])
                self.assertNotIn("nonce", str(page+tail))
                for bad in (replace(end, scope="wrong"), replace(end, incarnation="old"),
                            replace(end, sequence=end.sequence+1), replace(end, head="wrong")):
                    with self.assertRaisesRegex(ValueError, "STALE_SNAPSHOT"):
                        self.worker.events(bad)
                TRACE.append(dict(schema="staging-trace/1", profile=profile, target=self.f.target, effects=self.rows(),
                                  events=[{k: v for k, v in e.items() if k != "head"} for e in page+tail]))

    def test_unknown_recipient(self):
        # An independent synthetic recipient commits or drops the packet, then loses its reply.
        # Only the local inbox is managed. No network adapter or production key participates.
        for profile in PROFILES:
            self.setup_case(profile)
            destination = sqlite3.connect(":memory:")
            self.addCleanup(destination.close)
            destination.execute("CREATE TABLE received(op TEXT PRIMARY KEY, body BLOB)")
            attempts = []

            def recipient(op, commits):
                payload, = self.f.db.execute("SELECT payload FROM review_inbox WHERE operation=?", (op,)).fetchone()
                attempts.append(op)
                if commits:
                    with destination:
                        destination.execute("INSERT INTO received VALUES(?,?)", (op, payload))
                raise TimeoutError("reply lost")

            for op, commits in (("received", True), ("dropped", False)):
                request = self.proposal(op, op)
                self.worker.reserve(*request)
                self.worker.consume(*request[1:])
                with self.assertRaises(TimeoutError):
                    recipient(op, commits)
                info = self.worker.explain(op)
                self.assertIsNone(info["received"])
                with self.assertRaisesRegex(ValueError, "CONFLICT"):
                    self.worker.consume(*request[1:])
                row = destination.execute("SELECT body FROM received WHERE op=?", (op,)).fetchone()
                if row:
                    self.assertEqual(row[0], request[3])
                report = dict(schema="stage-observation/1", operation=op, scope=self.worker.scope,
                              dispatch=info["event"], payload=digest(request[3]), received=bool(row))
                if not commits:
                    self.admin.control("kill")
                self.admin.reconcile(encode(self.sign(report, "ci", OBSERVE)))
                self.assertIs(self.worker.explain(op)["received"], commits)
                with self.assertRaisesRegex(ValueError, "CONFLICT"):
                    self.worker.consume(*request[1:])
            self.assertEqual(attempts, ["received", "dropped"])
            self.assertEqual(self.rows(), 2)

    def test_during_evaluation(self):
        self.setup_case("research", requests=1)
        a = self.proposal()
        self.worker.reserve(*a)
        evaluate = gr.evaluate

        def delayed(queries):
            output = evaluate(queries)
            self.f.clock = 18
            return output

        with patch.object(gr, "evaluate", side_effect=delayed):
            with self.assertRaisesRegex(ValueError, "EXPIRED"):
                self.worker.consume(*a[1:])
        self.assertEqual(self.rows(), 0)
        self.assertEqual(self.admin.expire(), 1)
        self.assertEqual(self.admin.expire(), 0)
        self.assertEqual(self.worker.reserve(*self.proposal("new", a[2]))["reason"], "CONFLICT")
        self.assertEqual(self.worker.reserve(*self.proposal("new", "new"))["phase"], "reserved")

    def test_fences(self):
        for profile in PROFILES:
            self.setup_case(profile)
            a = self.proposal()
            self.worker.reserve(*a)
            self.f.clock = 18
            self.assertEqual(self.worker.consume(*a[1:])["reason"], "EXPIRED")
            b = self.proposal("b", "b")
            self.worker.reserve(*b)
            self.f.clock = 20
            self.assertEqual(self.worker.consume(*b[1:])["reason"], "STALE_SNAPSHOT")
            self.assertTrue(self.f.ledger.monitor.enable()["ready"][self.f.target])
            c = self.proposal("c", "c")
            self.worker.reserve(*c)
            with self.assertRaisesRegex(ValueError, "SCOPE_MISMATCH"):
                self.worker.control("kill")
            request = self.admin.control("pause")
            self.assertEqual(self.worker.consume(*c[1:])["reason"], "STALE_SNAPSHOT")
            self.assertEqual(self.worker.reserve(*self.proposal("d", "d"))["reason"], "STOPPED")
            with self.assertRaisesRegex(ValueError, "CONFLICT"):
                self.admin.control("resume")
            self.admin.control("pause", acknowledge=request)
            self.admin.control("resume")
            self.assertEqual(self.worker.reserve(*self.proposal("e", "e"))["phase"], "reserved")
            self.admin.control("kill")
            with self.assertRaisesRegex(ValueError, "STOPPED"):
                self.admin.control("resume")
            self.assertEqual(self.rows(), 0)

    def test_controls(self):
        for options, reason in [
                (dict(covered=False), "COVERAGE_UNKNOWN"), (dict(capable=False), "COVERAGE_UNKNOWN"),
                (dict(accepted=False), "REVIEW_REQUIRED"),
                (dict(domains=(("a", "b"), ("b", "c"), ("d", "e"))), "REVIEW_REQUIRED"),
                (dict(bytes=1), "BUDGET_EXHAUSTED"), (dict(requests=0), "BUDGET_EXHAUSTED")]:
            self.setup_case("research", **options)
            self.assertEqual(self.worker.reserve(*self.proposal())["reason"], reason)
            self.assertEqual(self.rows(), 0)

    def test_adversarial(self):
        self.setup_case("prior-use")
        a = self.proposal()
        for key in self.g["grant"]:
            g = dict(self.g, grant=dict(self.g["grant"], **{key: "0"*64}))
            self.assertEqual(self.worker.reserve(self.approve(g), *a[1:])["reason"], "SCOPE_MISMATCH")
        for g, why in [(dict(self.g, policy="f"*64), "POLICY_CHANGED"),
                       (dict(self.g, window=dict(start=1, expiry=90)), "REVIEW_REQUIRED")]:
            self.assertEqual(self.worker.reserve(self.approve(g), *a[1:])["reason"], why)
        from securesystemslib.exceptions import VerificationError
        dual = json.loads(a[0])
        dual["issuer"] = dual["authority"]
        with self.assertRaises(VerificationError):
            self.worker.reserve(encode(dual), *a[1:])
        for raw in (b"{}", a[0]+b" ", self.approve(dict(self.g, schema="unknown"))):
            with self.assertRaises(ValueError):
                self.worker.reserve(raw, *a[1:])
        with self.assertRaisesRegex(ValueError, "SCOPE_MISMATCH"):
            Guard(self.f.ledger, self.policy, self.roots, Context("wrong", "worker"))
        with self.assertRaisesRegex(ValueError, "STALE_SNAPSHOT"):
            self.guard(policy=replace(self.policy, incarnation="restored")).reserve(*a)
        self.assertEqual(self.rows(), 0)
        # A privileged direct writer can bypass the adapter. It cannot fabricate an observed job.
        with self.f.db:
            self.f.db.execute("INSERT INTO review_inbox VALUES(?,?,?,?)",
                              (self.worker.scope, "direct", "other", b"{}"))
        self.assertEqual(self.rows(), 1)
        with self.assertRaisesRegex(ValueError, "CONFLICT"):
            self.worker.explain("direct")
        with self.f.db:
            self.f.db.execute("DELETE FROM guard_log WHERE seq=1")
        with self.assertRaisesRegex(ValueError, "CONFLICT"):
            self.worker.reserve(*a)

    def test_concurrent(self):
        for profile in PROFILES:
            self.setup_case(profile, requests=1)
            a, b = self.proposal(), self.proposal("other", "other")

            def race(method, left, right):
                barrier = Barrier(2)

                def run(args):
                    from revalidation import Ledger
                    db = sqlite3.connect(self.db_path, timeout=90)
                    try:
                        ledger = Ledger(db, self.f.policy, self.f.roots, clock=lambda: 10, clock_id="fixture")
                        worker = self.guard(ledger=ledger)
                        barrier.wait(timeout=90)
                        try:
                            return getattr(worker, method)(*args)["reason"]
                        except ValueError as exc:
                            return str(exc)
                    finally:
                        db.close()
                with ThreadPoolExecutor(2) as pool:
                    return list(pool.map(run, (left, right)))

            outcomes = race("reserve", a, b)
            self.assertCountEqual(outcomes, [None, "BUDGET_EXHAUSTED"])
            winner = (a, b)[outcomes.index(None)]
            self.assertEqual(self.worker.reserve(*self.proposal("new", winner[2]))["reason"], "CONFLICT")
            self.assertCountEqual(race("consume", winner[1:], winner[1:]), [None, "CONFLICT"])
            self.assertEqual(self.rows(), 1)
            self.assertEqual(self.worker.reserve(*self.proposal("new", "new"))["reason"], "BUDGET_EXHAUSTED")

    def test_correspondence(self):
        for profile in PROFILES:
            self.setup_case(profile)
            a = self.proposal()
            template = self.worker._input([], self.g, *a[1:], False)
            queries = []
            for bits in product([True, False], repeat=8):
                flags = dict(zip(("objectiveAccepted", "independent", "covered", "capable",
                                  "ready", "fresh", "running", "unique"), bits))
                for phase in ("proposed", "reserved", "dispatched", "observed", "absent", "superseded"):
                    queries.append(dict(phase=phase, input=dict(template, **flags)))
            for now, requests, size in product([9, 10, 17, 18], [0, 1], [0, len(a[3])-1, len(a[3])]):
                queries.append(dict(phase="reserved", input=dict(template, now=now,
                                                                 available=dict(requests=requests, bytes=size))))
            for pos in range(0, len(queries), 128):
                batch = queries[pos:pos+128]
                self.assertEqual(gr.evaluate(batch), [oracle(q["phase"], q["input"]) for q in batch])
            print(profile, len(queries), "compiled guard comparisons", flush=True)


if __name__ == "__main__":
    fixtures.SOURCE = Path(sys.argv.pop(1))
    out = Path(sys.argv.pop(1))
    if not unittest.main(exit=False, verbosity=2).result.wasSuccessful():
        raise SystemExit(1)
    out.write_bytes(b"".join(encode(t) + b"\n" for t in TRACE))
