"""Replay each proposal through the public CLI and inspect its committed bookings and inbox."""
import argparse
from contextlib import closing
from copy import deepcopy
import json
from pathlib import Path
import sqlite3
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def call(*args, proposal=None):
    return subprocess.run([sys.executable, "-B", str(HERE / "review.py"), *map(str, args)],
                          input=json.dumps(proposal) if proposal is not None else None,
                          text=True, encoding="utf8", capture_output=True, check=True)


def save(path, obj):
    path.write_text(json.dumps(obj, indent=2) + "\n", encoding="utf8")


def validate(out):
    out.mkdir(parents=True, exist_ok=False)
    base = json.loads((HERE / "proposal.json").read_bytes())
    stale = deepcopy(base)
    stale["citations"][0]["key"]["revision"] = "rev-1"
    cases = [
        ("accepted", base, "dispatch", 9, 1),
        ("stale-source", stale, "staleOrInvalidCitation", 6, 0),
        ("over-budget", dict(base, size="extended"), "budgetRefused", 6, 0),
        ("excess-authority", dict(base, access="edit"), "handoffRefused", 6, 0),
    ]
    results = {}
    for label, proposal, expected, reserved, deliveries in cases:
        folder = out / label
        folder.mkdir()
        db = folder / "review.sqlite"
        call("init", db, "--manual-clock")
        save(folder / "proposal.json", proposal)
        receipt = json.loads(call("submit", db, "review-1", proposal=proposal).stdout)
        deliveries_list = json.loads(call("inbox", db).stdout)
        inbox = [json.loads(call("open", db, item["operation"]).stdout)["packet"] for item in deliveries_list]
        with closing(sqlite3.connect(db.resolve().as_uri() + "?mode=ro", uri=True)) as reader:
            actual = reader.execute("SELECT sum(units) FROM bookings").fetchone()[0]
        if (receipt["before"] != {"reserved": 6, "deliveries": 0} or
                (receipt["decision"], actual, len(inbox)) != (expected, reserved, deliveries) or
                receipt["after"] != {"reserved": actual, "deliveries": len(inbox)}):
            raise ValueError(f"{label}: unexpected outcome {receipt}")
        if inbox and (inbox[0]["report"] != proposal or inbox[0]["operation"] != "review-1" or
                      inbox[0]["grant"] != dict(holder="reviewer", tenant="team-a", resource="report",
                                               actions=["read"], start=4, expiry=8)):
            raise ValueError("reviewer received a different report or grant")
        save(folder / "receipt.json", receipt)
        save(folder / "inbox.json", inbox)
        results[label] = receipt
    db = out / "accepted/review.sqlite"
    for label, proposal, expected in [
            ("exact-retry", base, "replay"),
            ("changed-retry", dict(base, summary="Changed summary"), "budgetRefused")]:
        receipt = json.loads(call("submit", db, "review-1", proposal=proposal).stdout)
        if (receipt["decision"] != expected or receipt["before"] != receipt["after"] or
                receipt["after"] != {"reserved": 9, "deliveries": 1}):
            raise ValueError(f"{label}: unexpected retry outcome")
        results[label] = receipt
    if [json.loads(call("open", db, "review-1").stdout)["packet"]] != json.loads((out / "accepted/inbox.json").read_bytes()):
        raise ValueError("retry changed the delivered packet")
    save(out / "results.json", results)
    for label, receipt in results.items():
        print(label, receipt["decision"], receipt["after"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    validate(parser.parse_args().output.resolve())
