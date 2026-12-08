"""Review current applicability for a refund capture and a signed-export job."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import time

from securesystemslib.exceptions import FormatError, VerificationError

from documents import fields, label, nat, sha, validate_roots
from records import digest, encode, read, require, verified_with_signer

PROJECT = Path(__file__).resolve().parents[1]
ENGINE = PROJECT / ".lake/build/bin" / ("premise_review.exe" if os.name == "nt" else "premise_review")
ROLES = {"writer": "authority", "reader": "ci"}
MEDIA = "application/vnd.assurance.external-premise.{}.v1+json"


def scope(kind, value):
    if kind == "writer":
        fields(value, "tenant", "policy", "store", "capture", "writerDigest")
        sha(value["writerDigest"])
    else:
        fields(value, "tenant", "policy", "job", "name")
    for part in value.values():
        label(part)


def admit(kind, path, roots):
    try:
        if path is None:
            return None, {"status": "missing"}
        packet = read(path)
        body, signer = verified_with_signer(packet, roots, ROLES[kind], MEDIA.format(kind))
        fields(body, "scope", "start", "expiry", "observation")
        scope(kind, body["scope"])
        nat(body["start"])
        nat(body["expiry"])
        require(body["start"] < body["expiry"], "empty evidence window")
        observation = body["observation"]
        if kind == "writer":
            flags = ("contenderSawBusy", "retriedFromCommittedBalance", "allWritesMediated")
            fields(observation, *flags)
        else:
            flags = ("independentConsumerPath",)
            fields(observation, *flags, "readDigest")
            if observation["readDigest"] is not None:
                sha(observation["readDigest"])
        require(all(type(observation[key]) is bool for key in flags), "expected boolean observation")
        return body, dict(status="verified", signer=signer, digest=digest(encode(packet)), scope=body["scope"],
                          start=body["start"], expiry=body["expiry"])
    except FileNotFoundError:
        return None, {"status": "missing"}
    except (OSError, ValueError, TypeError, KeyError, AttributeError, FormatError, VerificationError):
        return None, {"status": "unverified"}


def review(request, roots, now, writer=None, reader=None):
    validate_roots(roots)
    fields(request, "refund", "exportSubject")
    scope("writer", request["refund"])
    scope("reader", request["exportSubject"])
    nat(now)
    data = dict(request, now=now)
    admissions = {}
    for kind, path in (("writer", writer), ("reader", reader)):
        data[kind], admissions[kind] = admit(kind, path, roots)
    output = subprocess.run([ENGINE], input=encode(data), capture_output=True, timeout=15, check=True)
    return dict(asOf=now, request=request, guarantees=json.loads(output.stdout), evidence=admissions)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("request", type=Path)
    parser.add_argument("roots", type=Path)
    parser.add_argument("--writer", type=Path)
    parser.add_argument("--reader", type=Path)
    parser.add_argument("--at", type=int, help="historical evaluation time, default current Unix time")
    args = parser.parse_args()
    now = int(time.time()) if args.at is None else args.at
    print(json.dumps(review(read(args.request), read(args.roots), now, args.writer, args.reader), indent=2))
