"""Authenticate a producer manifest and classify an independently collected download."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess

from securesystemslib.exceptions import FormatError, VerificationError

from documents import fields, label, sha
from records import digest, encode, read, require, verified_with_signer

MEDIA = "application/vnd.assurance.export-manifest.v1+json"
PROJECT = Path(__file__).resolve().parents[1]
GATE = PROJECT / ".lake/build/bin" / ("observe_signed_export.exe" if os.name == "nt" else "observe_signed_export")


def subject(value):
    fields(value, "tenant", "policy", "job", "name")
    for part in value.values():
        label(part)


def check_pin(pin):
    fields(pin, "tenant", "policy", "producer")
    label(pin["tenant"])
    label(pin["policy"])
    producer = pin["producer"]
    fields(producer, "id", "key")
    sha(producer["id"])
    key = producer["key"]
    fields(key, "keytype", "scheme", "keyval")
    fields(key["keyval"], "public")
    raw = key["keyval"]["public"]
    sha(raw)
    require(key["keytype"] == key["scheme"] == "ed25519" and
            digest(encode(key)) == producer["id"], "invalid producer key pin")


def binding(path, pin, requested):
    try:
        packet = read(path)
    except FileNotFoundError:
        return None, "missing"
    except (OSError, ValueError):
        return None, "unreadable"
    try:
        body, _ = verified_with_signer(packet, {"keys": {"producer": pin["producer"]}}, "producer", MEDIA)
        fields(body, "subject", "sha256")
        subject(body["subject"])
        sha(body["sha256"])
    except (ValueError, TypeError, KeyError, AttributeError, FormatError, VerificationError):
        return None, "invalid"
    if any(pin[k] != body["subject"][k] for k in ("tenant", "policy")):
        return None, "outside signer scope"
    return body, "verified" if body["subject"] == requested else "verified for a different subject"


def observe(requested, completion, pin, manifest, download):
    subject(requested)
    check_pin(pin)
    if completion is not None:
        label(completion)
    producer, status = binding(manifest, pin, requested)
    try:
        with download.open("rb") as stream:
            actual = hashlib.file_digest(stream, "sha256").hexdigest()
    except OSError:
        actual = None
    evidence = dict(requested=requested, producer=producer, completion=completion, readDigest=actual)
    run = subprocess.run([GATE], input=json.dumps(evidence), capture_output=True,
                         text=True, timeout=15, check=True)
    verdict = run.stdout.strip()
    require(verdict in {"matched", "mismatch", "indeterminate"}, "unexpected Lean verdict")
    return dict(verdict=verdict, authentication=status, pinnedKey=pin["producer"]["id"], evidence=evidence)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("request", "pin", "manifest", "download"):
        parser.add_argument(arg, type=Path)
    parser.add_argument("--completed-job", help="job ID from a completed status read; omit if unavailable")
    args = parser.parse_args()
    print(json.dumps(observe(read(args.request), args.completed_job, read(args.pin),
                             args.manifest, args.download), indent=2))
