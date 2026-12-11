"""Recheck a signed refund receipt with a supplied public root and gate, without a database."""
import argparse
from base64 import b64decode
import json
from pathlib import Path
import re
import subprocess
import sys

from securesystemslib.exceptions import Error
from documents import fields, label, sha
from records import digest, encode, read, require, verified_with_signer
from refund_metadata import AXIOMS, MEDIA, METHOD, NAMES, PROJECT, SCHEMA, TARGET, proof_metadata, toolchain

EXIT = {"verified": 0, "contradicted": 1, "indeterminate": 2}


def natural(n):
    require(type(n) is int and n >= 0, "expected nonnegative integer")


def row(r, *, committed=False):
    fields(r, "id", "units")
    label(r["id"])
    natural(r["units"])
    require(not committed or r["units"] > 0, "zero-unit committed row")


def signed_payload(packet, roots):
    if isinstance(packet, dict) and set(packet) == {"receipt", "verification", "note"}:
        packet = packet["receipt"]
    p, _ = verified_with_signer(packet, roots, "refund", MEDIA)
    require(encode(p) == b64decode(packet["payload"]), "noncanonical payload")
    fields(p, "schema", "requirement", "theorems", "gate", "input", "decision", "writerView",
           "observation", "premises", "sequence")
    require(p["schema"] == SCHEMA, "unexpected schema")
    fields(p["requirement"], "id", "revision")
    for v in p["requirement"].values():
        label(v)
    require(type(p["theorems"]) is list and [t["name"] for t in p["theorems"]] == NAMES,
            "wrong theorem inventory")
    for t in p["theorems"]:
        fields(t, "name", "statementSha256", "axioms")
        sha(t["statementSha256"])
        require(type(t["axioms"]) is list and t["axioms"] == sorted(set(t["axioms"])) and
                set(t["axioms"]) <= AXIOMS, "invalid axiom inventory")
    g = p["gate"]
    fields(g, "sha256", "target", "platform", "toolchain", "commit")
    sha(g["sha256"])
    label(g["platform"])
    label(g["toolchain"])
    require(g["target"] == TARGET and re.fullmatch("[0-9a-f]{40}", g["commit"]), "invalid gate identity")
    natural(p["sequence"])
    require(p["sequence"] > 0, "sequence starts at one")
    fields(p["premises"], "serializedWriters", "exclusiveMediation", "immutableCapture")
    for premise in p["premises"].values():
        require(premise == {"status": "assumed"}, "this schema supplies no premise evidence")
    return p


def input_envelope(obj):
    fields(obj, "envelope", "sha256")
    e = obj["envelope"]
    require(digest(encode(e)) == obj["sha256"], "input digest differs")
    fields(e, "captured", "request", "ledger")
    natural(e["captured"])
    row(e["request"])
    require(type(e["ledger"]) is list, "expected ledger rows")
    for r in e["ledger"]:
        row(r, committed=True)
    require(len({r["id"] for r in e["ledger"]}) == len(e["ledger"]), "duplicate ledger ID")
    return e


def compare_views(p, e):
    w, o = p["writerView"], p["observation"]
    fields(w, "capture", "before", "after")
    fields(o, "capture", "method", "rows", "total")
    label(w["capture"])
    require(w["capture"] == o["capture"] and o["method"] == METHOD, "observation scope or method differs")
    for total in [w["before"], w["after"], o["total"]]:
        natural(total)
    require(type(o["rows"]) is list, "expected observed rows")
    for r in o["rows"]:
        row(r, committed=True)
    before = sum(r["units"] for r in e["ledger"])
    expected = list(reversed(e["ledger"]))
    if p["decision"] == "book":
        expected.append(e["request"])
    require(o["rows"] == expected, "committed rows differ from the gate-authorized change")
    after = sum(r["units"] for r in expected)
    require(w["before"] == before and w["after"] == o["total"] == after, "refund totals disagree")


def verify(packet, roots, gate=None, proofs=False, project=PROJECT):
    check = 1
    try:
        p = signed_payload(packet, roots)
        check = 2
        e = input_envelope(p["input"])
        check = 3
        if gate is None:
            raise OSError("no gate supplied")
        gate = Path(gate).resolve()
        if digest(gate.read_bytes()) != p["gate"]["sha256"]:
            raise OSError("gate SHA-256 differs from recorded binary")
        run = subprocess.run([str(gate)], input=encode(e) + b"\n", capture_output=True, timeout=15)
        require(run.returncode == 0, "gate rejected input")
        decision = run.stdout.decode().strip()
        require(decision in ("book", "refuse", "replay") and p["decision"] == decision, "gate decision differs")
        check = 4
        compare_views(p, e)
        check = 5
        require(p["observation"]["total"] <= e["captured"], "committed total exceeds capture")
        if proofs:
            check = 6
            pin, _ = toolchain(project)
            if pin != p["gate"]["toolchain"]:
                raise OSError("receipt toolchain unavailable")
            info = proof_metadata(project, recheck=True)
            require(all(p[k] == info[k] for k in ("theorems", "requirement")),
                    "requirement, statement digest or axiom inventory differs")
        return {"verdict": "verified", "checksPassed": check}
    except (OSError, subprocess.TimeoutExpired) as exc:
        return dict(verdict="indeterminate", check=check, reason=str(exc))
    except subprocess.CalledProcessError as exc:
        detail = (exc.stdout or "") + (exc.stderr or "")
        return dict(verdict="contradicted", check=check, reason=f"{exc}: {detail[-2000:]}")
    except (Error, ValueError, KeyError, IndexError, TypeError, AttributeError) as exc:
        return dict(verdict="contradicted", check=check, reason=str(exc))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("receipt", type=Path)
    ap.add_argument("--roots", type=Path, required=True)
    ap.add_argument("--gate", type=Path)
    ap.add_argument("--proofs", action="store_true")
    args = ap.parse_args()
    try:
        result = verify(read(args.receipt), read(args.roots), args.gate, args.proofs)
    except OSError as exc:
        result = dict(verdict="indeterminate", check=1, reason=str(exc))
    except ValueError as exc:
        result = dict(verdict="contradicted", check=1, reason=str(exc))
    print(json.dumps(result))
    return EXIT[result["verdict"]]


if __name__ == "__main__":
    sys.exit(main())
