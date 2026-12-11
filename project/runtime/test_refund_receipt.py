"""Genuine, re-signed and observation controls for portable refund receipts."""
import base64
from contextlib import closing
from copy import deepcopy
import importlib.util
import json
from pathlib import Path
import shutil
import tempfile
import unittest

from securesystemslib.dsse import Envelope
from securesystemslib.signer import CryptoSigner

from records import encode, read
from refund_metadata import GATE, MEDIA, PROJECT, emission_metadata, proof_metadata
from refund_receipt import RefundReceipts
from verify_receipt import verify

spec = importlib.util.spec_from_file_location("refund_replay", PROJECT.parent / "examples/partial-refunds/validate.py")
replay = importlib.util.module_from_spec(spec)
spec.loader.exec_module(replay)


class ReceiptControls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.temp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.temp.cleanup)
        cls.tmp = Path(cls.temp.name)
        cls.metadata = emission_metadata()
        cls.recorder = RefundReceipts(cls.tmp / "receipts", cls.metadata)
        db = cls.tmp / "controls.db"
        replay.init(db)
        with closing(replay.connect(db)) as writer:
            for name, units in [("A", 35), ("B", 70), ("A", 35)]:
                replay.submit(writer, "sale", name, units, cls.recorder)
        cls.packets = {}
        for path in cls.recorder.directory.glob("controls-*.json"):
            packet = read(path)
            cls.packets[cls.body(packet)["decision"]] = packet

    @staticmethod
    def body(packet):
        return json.loads(base64.b64decode(packet["payload"]))

    def signed(self, body, signer=None):
        env = Envelope(encode(body), MEDIA, {})
        env.sign(signer or self.recorder.signer)
        return env.to_dict()

    def verdict(self, packet, verdict, check=None, **kw):
        kw.setdefault("gate", GATE)
        result = verify(packet, self.recorder.roots, **kw)
        self.assertEqual((result["verdict"], result.get("check")), (verdict, check), result)
        return result

    def test_genuine_book_refuse_replay(self):
        self.assertEqual(set(self.packets), {"book", "refuse", "replay"})
        for index, decision in enumerate(("book", "refuse", "replay"), 1):
            with self.subTest(decision=decision):
                self.verdict(self.packets[decision], "verified")
                self.assertEqual(self.body(self.packets[decision])["sequence"], index)

    def test_unsigned_edit(self):
        packet = deepcopy(self.packets["book"])
        body = self.body(packet)
        body["sequence"] += 1
        packet["payload"] = base64.b64encode(encode(body)).decode()
        self.verdict(packet, "contradicted", 1)

    def test_outside_signer(self):
        self.verdict(self.signed(self.body(self.packets["book"]), CryptoSigner.generate_ed25519()),
                     "contradicted", 1)

    def test_resigned_wrong_decision(self):
        p = self.body(self.packets["refuse"])
        p["decision"] = "book"
        self.verdict(self.signed(p), "contradicted", 3)

    def test_resigned_stale_digest(self):
        p = self.body(self.packets["book"])
        p["input"]["envelope"]["request"]["units"] += 1
        self.verdict(self.signed(p), "contradicted", 2)

    def test_resigned_observed_36(self):
        p = self.body(self.packets["book"])
        p["observation"]["rows"][0]["units"] = p["observation"]["total"] = 36
        self.verdict(self.signed(p), "contradicted", 4)

    def test_actual_bypassing_writer(self):
        class BypassBeforeRead(RefundReceipts):
            def record(self, database, *args):
                with closing(replay.connect(database)) as other:
                    other.execute("INSERT INTO refund VALUES ('sale', 'bypass', 1)")
                super().record(database, *args)

        recorder = BypassBeforeRead(self.tmp / "bypass-observed", self.metadata)
        db = self.tmp / "bypass.db"
        replay.init(db)
        with closing(replay.connect(db)) as writer:
            replay.submit(writer, "sale", "A", 35, recorder)
        packet = read(next(recorder.directory.glob("bypass-*.json")))
        p = self.body(packet)
        self.assertEqual((p["writerView"]["after"], p["observation"]["total"]), (35, 36))
        result = verify(packet, recorder.roots, GATE)
        self.assertEqual((result["verdict"], result["check"]), ("contradicted", 4))

    def test_missing_and_different_gate(self):
        self.verdict(self.packets["book"], "indeterminate", 3, gate=None)
        self.verdict(self.packets["book"], "indeterminate", 3, gate=Path(__file__))

    def test_deterministic_payload_with_fresh_key(self):
        recorder = RefundReceipts(self.tmp / "second", self.metadata)
        db = self.tmp / "again.db"
        replay.init(db)
        with closing(replay.connect(db)) as writer:
            replay.submit(writer, "sale", "A", 35, recorder)
        packet = read(next(recorder.directory.glob("again-*.json")))
        self.assertEqual(packet["payload"], self.packets["book"]["payload"])
        self.assertNotEqual(packet["signatures"], self.packets["book"]["signatures"])

    def test_changed_proposition_and_rewritten_proof(self):
        # Isolate source and build products. Never mutate the checkout being attested.
        scratch = self.tmp / "proofs"
        scratch.mkdir()
        for name in ("lean-toolchain", "lakefile.lean", "lake-manifest.json", "RefundReceiptInfo.lean"):
            shutil.copy2(PROJECT / name, scratch / name)
        for name in ("AssuranceLean", "AssuranceRuntime", "AssuranceLib"):
            shutil.copytree(PROJECT / name, scratch / name)
        src = scratch / "AssuranceRuntime/Refunds.lean"
        head, sep, tail = src.read_text(encoding="utf-8").partition("theorem competing_refund_cannot_book")
        statement, sep2, ending = tail.partition(" := by\n")
        original_proof, sep3, suffix = ending.partition("\nend AssuranceRuntime.Refunds")
        self.assertTrue(sep and sep2 and sep3)
        # Keep the old derivation as the left disjunct so its axiom dependencies stay comparable.
        weakened_proof = "\n".join("  " + line for line in original_proof.rstrip().splitlines())
        src.write_text(head + sep + statement + " ∨ True := by\n  exact Or.inl (by\n" +
                       weakened_proof + ")\n" + sep3 + suffix, encoding="utf-8")
        result = self.verdict(self.packets["book"], "contradicted", 6, proofs=True, project=scratch)
        self.assertIn("statement digest", result["reason"])
        weakened = proof_metadata(scratch, recheck=False)["theorems"][-1]
        original = self.metadata["theorems"][-1]
        self.assertEqual(weakened["name"], original["name"])
        self.assertNotEqual(weakened["statementSha256"], original["statementSha256"])
        rewritten = "\n".join("  " + line for line in original_proof.rstrip().splitlines())
        src.write_text(head + sep + statement + sep2 + "  exact id (by\n" + rewritten + ")\n" + sep3 + suffix,
                       encoding="utf-8")
        self.verdict(self.packets["book"], "verified", proofs=True, project=scratch)


if __name__ == "__main__":
    unittest.main(verbosity=2)
