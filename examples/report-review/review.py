"""Submit an untrusted report proposal to the three Lean contracts and a local reviewer inbox."""
import argparse
from contextlib import closing
import json
from pathlib import Path
import sqlite3
import subprocess
import sys

PROJECT = Path(__file__).resolve().parents[2] / "project"


def connect(store, mode):
    return sqlite3.connect(store.resolve().as_uri() + "?mode=" + mode, uri=True, timeout=60)


def initialize(store):
    with closing(connect(store, "rwc")) as db, db:
        db.execute("BEGIN IMMEDIATE")
        db.execute("CREATE TABLE bookings (operation TEXT PRIMARY KEY, action TEXT NOT NULL, "
                   "units INTEGER NOT NULL CHECK(units >= 0))")
        db.execute("CREATE TABLE inbox (operation TEXT PRIMARY KEY REFERENCES bookings(operation), "
                   "packet TEXT NOT NULL)")
        db.execute("INSERT INTO bookings VALUES (?, ?, ?)", ("prior-job", "prior-work", 6))


def snapshot(db):
    return {"reserved": db.execute("SELECT coalesce(sum(units), 0) FROM bookings").fetchone()[0],
            "deliveries": db.execute("SELECT count(*) FROM inbox").fetchone()[0]}


def submit(store, operation, proposal):
    if not operation.strip():
        raise ValueError("operation must be nonempty")
    with closing(connect(store, "rw")) as db, db:
        db.execute("PRAGMA foreign_keys = ON")
        db.execute("BEGIN IMMEDIATE")
        before = snapshot(db)
        ledger = [dict(operation=op, action=action, units=units) for op, action, units in
                  db.execute("SELECT operation, action, units FROM bookings ORDER BY operation")]
        request = dict(operation=operation, ledger=ledger, proposal=proposal)
        gate = subprocess.run(["lake", "env", "lean", "--run", "ReportReviewGate.lean"], cwd=PROJECT,
                              input=json.dumps(request), text=True, encoding="utf8",
                              capture_output=True, timeout=60)
        if gate.returncode:
            raise ValueError("Lean gate failed: " + (gate.stderr or gate.stdout).strip())
        checked = json.loads(gate.stdout)
        decision = checked["decision"]
        if decision == "dispatch":
            booking = checked["booking"]
            db.execute("INSERT INTO bookings VALUES (?, ?, ?)",
                       (booking["operation"], booking["action"], booking["units"]))
            packet = {"report": checked["report"], "grant": checked["grant"]}
            db.execute("INSERT INTO inbox VALUES (?, ?)", (operation, json.dumps(packet)))
        elif decision not in {"staleOrInvalidCitation", "budgetRefused", "handoffRefused", "replay"}:
            raise ValueError("unrecognized Lean decision")
        return dict(operation=operation, decision=decision, price=checked["price"],
                    before=before, after=snapshot(db))


def read_inbox(store):
    with closing(connect(store, "ro")) as db:
        rows = db.execute("SELECT operation, packet FROM inbox ORDER BY operation")
        return [dict(operation=op, **json.loads(packet)) for op, packet in rows]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    for command in ("init", "submit", "inbox"):
        sub = commands.add_parser(command)
        sub.add_argument("store", type=Path)
        if command == "submit":
            sub.add_argument("operation")
            sub.add_argument("--proposal", type=Path, help="JSON file (default: read JSON from stdin)")
    args = parser.parse_args()
    if args.command == "init":
        initialize(args.store)
        return
    if args.command == "inbox":
        output = read_inbox(args.store)
    else:
        raw = args.proposal.read_bytes() if args.proposal else sys.stdin.buffer.read()
        output = submit(args.store, args.operation, json.loads(raw))
    print(json.dumps(output, indent=2))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, OSError, sqlite3.Error, subprocess.TimeoutExpired) as error:
        sys.exit(str(error))
