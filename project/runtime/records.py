"""Canonical encodings and role-specific DSSE verification."""
import hashlib
import json
from copy import deepcopy
from pathlib import Path
from securesystemslib.dsse import Envelope
from securesystemslib.signer import Key

def require(condition, message):
    if not condition:
        raise ValueError(message)


def encode(obj):
    return json.dumps(obj, ensure_ascii=True, sort_keys=True, separators=(",", ":")).encode()


def digest(data):
    return hashlib.sha256(data).hexdigest()


def read(path):
    return json.loads(Path(path).read_bytes())


def write(path, obj):
    with Path(path).open("xb") as f:
        f.write(encode(obj) + b"\n")


def verified_with_signer(doc, roots, role, media):
    require(isinstance(doc, dict) and set(doc) == {"payload", "payloadType", "signatures"},
            "unexpected envelope fields")
    signatures = doc["signatures"]
    require(isinstance(signatures, list) and len(signatures) == 1 and
            isinstance(signatures[0], dict) and set(signatures[0]) == {"keyid", "sig"},
            "expected one role signature")
    env = Envelope.from_dict(deepcopy(doc))
    require(env.to_dict() == doc, "noncanonical signed envelope")
    require(env.payload_type == media, "unexpected signed payload type")
    pub = roots["keys"][role]
    signers = env.verify([Key.from_dict(pub["id"], dict(pub["key"]))], 1)
    signer, = signers
    return json.loads(env.payload), signer
