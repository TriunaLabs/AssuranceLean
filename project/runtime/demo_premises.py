"""Collect synthetic audit records from the public adapters and replay applicability controls."""
import argparse
import importlib.util
import json
from pathlib import Path
import shutil
import subprocess
import sys

from securesystemslib.dsse import Envelope
from securesystemslib.signer import CryptoSigner

import observe_signed_export as export
import premise_review as premises
from records import digest, encode, read, require, write

ADAPTER = premises.PROJECT.parent / "examples/partial-refunds/validate.py"


def signed(signer, media, body):
    packet = Envelope(encode(body), media, {})
    packet.sign(signer)
    return packet.to_dict()


def collect(out, keys, request):
    spec = importlib.util.spec_from_file_location("refund_adapter", ADAPTER)
    adapter = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(adapter)
    race = adapter.race(out / "refund.sqlite", ("first", 35), ("second", 25), "refuse")
    first, second = race["requests"]
    writer = dict(contenderSawBusy=race["contention"] == "SQLITE_BUSY",
                  retriedFromCommittedBalance=second["before"] == first["after"],
                  allWritesMediated=True)  # Fixture audit assertion for this disposable store.
    write(out / "refund-race.json", race)

    subject = request["exportSubject"]
    producer = keys["service"]
    pin = dict(tenant=subject["tenant"], policy=subject["policy"],
               producer=dict(id=producer.public_key.keyid, key=producer.public_key.to_dict()))
    produced, download, manifest = (out / name for name in ("produced.bin", "download.bin", "manifest.json"))
    produced.write_bytes(b"reviewed example report")
    write(manifest, signed(producer, export.MEDIA, dict(subject=subject, sha256=digest(produced.read_bytes()))))
    shutil.copyfile(produced, download)
    result = export.observe(subject, subject["job"], pin, manifest, download)
    require(result["verdict"] == "matched", "signed export did not match")
    write(out / "export-receipt.json", result)
    reader = dict(independentConsumerPath=True, readDigest=result["evidence"]["readDigest"])
    return dict(writer=writer, reader=reader)


def run(out):
    out.mkdir(parents=True, exist_ok=False)
    keys = {role: CryptoSigner.generate_ed25519() for role in ("authority", "issuer", "service", "ci")}
    roots = {"keys": {role: dict(id=k.public_key.keyid, key=k.public_key.to_dict()) for role, k in keys.items()}}
    write(out / "roots.json", roots)
    request = dict(refund=dict(tenant="north", policy="refund/1", store="refund.sqlite", capture="sale",
                               writerDigest=digest(ADAPTER.read_bytes())),
                   exportSubject=dict(tenant="north", policy="export/1", job="job-2", name="report.bin"))
    write(out / "request.json", request)
    observed = collect(out, keys, request)
    subjects = dict(writer=request["refund"], reader=request["exportSubject"])

    def record(kind, name, signer=None, **changes):
        path = out / f"{kind}-{name}.json"
        body = dict(scope=subjects[kind], start=10, expiry=20, observation=observed[kind])
        body.update(changes)
        write(path, signed(signer or keys[premises.ROLES[kind]], premises.MEDIA.format(kind), body))
        return path

    good = {kind: record(kind, "good") for kind in subjects}
    names = {"refund": ("refund_cap_from_capture", "SerializedWriter"),
             "export": ("matched_iff_bound_bytes", "IndependentRead")}
    summary = {}

    def check(name, writer, reader, refund_reason, export_reason, now=15, unverified=None):
        args = [sys.executable, "-B", str(Path(premises.__file__)), str(out / "request.json"),
                str(out / "roots.json"), "--at", str(now)]
        for kind, path in (("writer", writer), ("reader", reader)):
            if path is not None:
                args.extend(["--" + kind, str(path)])
        reply = json.loads(subprocess.run(args, check=True, capture_output=True).stdout)
        for key, reason in (("refund", refund_reason), ("export", export_reason)):
            g = reply["guarantees"][key]
            theorem, premise = names[key]
            status = "supported" if reason == "supported" else "needsReview"
            require(g["guarantee"].split(".")[-1] == theorem and g["premise"].split(".")[-1] == premise and
                    (g["proof"], g["reason"], g["applicability"]) == ("checked", reason, status), name)
        if unverified:
            require(reply["evidence"][unverified]["status"] == "unverified", "unexpected trust verdict")
        write(out / ("review-" + name + ".json"), reply)
        summary[name] = {key: g["reason"] for key, g in reply["guarantees"].items()}

    check("at-start", **good, refund_reason="supported", export_reason="supported", now=10)
    check("last-valid", **good, refund_reason="supported", export_reason="supported", now=19)
    check("both-expired", **good, refund_reason="expired", export_reason="expired", now=20)
    check("both-missing", None, None, "missing", "missing")
    for kind in subjects:
        wrong = dict(subjects[kind], tenant="south")
        other = dict(subjects[kind])
        other["capture" if kind == "writer" else "job"] = "other"
        weak = dict(observed[kind])
        weak["allWritesMediated" if kind == "writer" else "independentConsumerPath"] = False
        cases = [
            ("missing", None, "missing"),
            ("expired", record(kind, "expired", expiry=15), "expired"),
            ("wrong-tenant", record(kind, "south", scope=wrong), "wrongTenant"),
            ("wrong-subject", record(kind, "other", scope=other), "wrongScope"),
            ("future", record(kind, "future", start=16), "future"),
            ("insufficient", record(kind, "insufficient", observation=weak), "insufficient"),
            ("wrong-signer", record(kind, "wrong-signer", signer=keys["service"]), "missing"),
        ]
        for scenario, path, reason in cases:
            pair = dict(good)
            pair[kind] = path
            check(f"{kind}-{scenario}", **pair, refund_reason=reason if kind == "writer" else "supported",
                  export_reason=reason if kind == "reader" else "supported",
                  unverified=kind if scenario == "wrong-signer" else None)
    write(out / "controls.json", summary)
    published = (premises.PROJECT.parent / "docs/premise-controls.js").read_text(encoding="utf-8")
    snapshot = "// Recorded by project/runtime/demo_premises.py\nconst premiseControls = "
    require(published.startswith(snapshot) and published.rstrip().endswith(";") and
            json.loads(published[len(snapshot):].rstrip()[:-1]) == summary, "tutorial controls differ from replay")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    run(parser.parse_args().output)
