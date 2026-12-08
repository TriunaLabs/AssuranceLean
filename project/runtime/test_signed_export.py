"""Exercise the signature bridge and the compiled Lean gate on synthetic exports."""
from base64 import b64encode
import hashlib
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from securesystemslib.dsse import Envelope
from securesystemslib.signer import CryptoSigner

from observe_signed_export import MEDIA, observe
from records import encode


class ExportControls(unittest.TestCase):
    def setUp(self):
        self.tmp = TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.manifest = Path(self.tmp.name) / "manifest.json"
        self.file = Path(self.tmp.name) / "export.bin"
        self.file.write_bytes(b"release B")
        self.signer = CryptoSigner.generate_ed25519()
        pub = self.signer.public_key
        self.pin = dict(tenant="team-a", policy="p1", producer=dict(id=pub.keyid, key=pub.to_dict()))
        self.request = dict(tenant="team-a", policy="p1", job="job-2", name="report.bin")
        self.body = dict(subject=self.request, sha256=hashlib.sha256(self.file.read_bytes()).hexdigest())

    def sign(self, body=None, signer=None, media=MEDIA):
        env = Envelope(encode(self.body if body is None else body), media, {})
        env.sign(signer or self.signer)
        return env.to_dict()

    def check(self, verdict, authentication, packet=None, completion="job-2"):
        if packet is not None:
            self.manifest.write_bytes(encode(packet))
        result = observe(self.request, completion, self.pin, self.manifest, self.file)
        self.assertEqual((result["verdict"], result["authentication"]), (verdict, authentication))

    def test_download(self):
        packet = self.sign()
        self.check("matched", "verified", packet)
        self.file.write_bytes(b"release A")
        self.check("mismatch", "verified")
        self.file.unlink()
        self.check("indeterminate", "verified")

    def test_completion(self):
        self.check("indeterminate", "verified", self.sign(), completion=None)
        self.check("mismatch", "verified", completion="job-1")

    def test_scope(self):
        for field in self.request:
            with self.subTest(field=field):
                body = dict(self.body, subject=dict(self.request, **{field:"other"}))
                auth = "outside signer scope" if field in ("tenant", "policy") else "verified for a different subject"
                self.check("indeterminate", auth, self.sign(body))

    def test_signature(self):
        self.check("indeterminate", "missing")
        packet = self.sign()
        packet["payload"] = b64encode(encode(dict(self.body, sha256="0"*64))).decode()
        self.check("indeterminate", "invalid", packet)
        forged = self.sign(signer=CryptoSigner.generate_ed25519())
        forged["signatures"][0]["keyid"] = self.pin["producer"]["id"]
        self.check("indeterminate", "invalid", forged)
        self.check("indeterminate", "invalid", self.sign(media="application/json"))
        self.check("indeterminate", "invalid", self.sign(dict(self.body, sha256="broken")))

    def test_invalid_pin(self):
        self.pin["producer"]["id"] = "0"*64
        with self.assertRaisesRegex(ValueError, "invalid producer key pin"):
            observe(self.request, "job-2", self.pin, self.manifest, self.file)


if __name__ == "__main__":
    unittest.main(verbosity=2)
