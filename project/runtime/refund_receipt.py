"""Issue one signed refund receipt after observing the committed SQLite state."""
from contextlib import closing
from pathlib import Path
import sqlite3

from securesystemslib.dsse import Envelope
from securesystemslib.signer import CryptoSigner

from refund_metadata import MEDIA, METHOD, SCHEMA
from records import digest, encode, write


class RefundReceipts:
    def __init__(self, directory, metadata):
        self.directory = Path(directory)
        self.directory.mkdir(parents=True, exist_ok=False)
        self.metadata = metadata
        self.signer = CryptoSigner.generate_ed25519()
        key = self.signer.public_key
        self.roots = {"keys": {"refund": {"id": key.keyid, "key": key.to_dict()}}}
        write(self.directory / "roots.json", self.roots)

    def record(self, database, sequence, envelope, decision, writer):
        capture = writer["capture"]
        uri = Path(database).resolve().as_uri() + "?mode=ro"
        with closing(sqlite3.connect(uri, uri=True)) as observer:
            rows = [dict(id=i, units=u) for i, u in observer.execute(
                "SELECT id, units FROM refund WHERE capture=? ORDER BY rowid", (capture,))]
        observation = dict(capture=capture, rows=rows, total=sum(r["units"] for r in rows), method=METHOD)
        payload = dict(schema=SCHEMA, **self.metadata, sequence=sequence, decision=decision,
                       input=dict(envelope=envelope, sha256=digest(encode(envelope))), writerView=writer,
                       observation=observation, premises={p: {"status": "assumed"}
                           for p in ("serializedWriters", "exclusiveMediation", "immutableCapture")})
        packet = Envelope(encode(payload), MEDIA, {})
        packet.sign(self.signer)
        name = f"{Path(database).stem}-{digest(encode(capture))[:16]}-{sequence}.json"
        write(self.directory / name, packet.to_dict())
