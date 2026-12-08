"""Submit an untrusted report proposal to the three Lean contracts and a local reviewer inbox."""
import argparse
from contextlib import closing
import json
from pathlib import Path
import sqlite3
import subprocess
import sys
import time

PROJECT = Path(__file__).resolve().parents[2] / "project"


def connect(store, mode):
    return sqlite3.connect(store.resolve().as_uri() + "?mode=" + mode, uri=True, timeout=60)


def create_access_state(db, manual, initial_tick):
    db.execute("CREATE TABLE review_clock (id INTEGER PRIMARY KEY CHECK(id = 1), "
               "origin INTEGER NOT NULL, tick INTEGER NOT NULL, manual INTEGER NOT NULL)")
    db.execute("INSERT INTO review_clock VALUES (1, ?, ?, ?)", (int(time.time()), initial_tick, manual))
    db.execute("CREATE TABLE revoked_opens (operation TEXT PRIMARY KEY REFERENCES inbox(operation))")
    db.execute("PRAGMA user_version = 1")


def initialize(store, manual=False):
    with closing(connect(store, "rwc")) as db, db:
        db.execute("BEGIN IMMEDIATE")
        db.execute("CREATE TABLE bookings (operation TEXT PRIMARY KEY, action TEXT NOT NULL, "
                   "units INTEGER NOT NULL CHECK(units >= 0))")
        db.execute("CREATE TABLE inbox (operation TEXT PRIMARY KEY REFERENCES bookings(operation), "
                   "packet TEXT NOT NULL)")
        db.execute("INSERT INTO bookings VALUES (?, ?, ?)", ("prior-job", "prior-work", 6))
        create_access_state(db, manual, 4)


def begin_host(db):
    db.execute("PRAGMA foreign_keys = ON")
    db.execute("BEGIN IMMEDIATE")
    version = db.execute("PRAGMA user_version").fetchone()[0]
    if version == 0:
        # Older stores lack time provenance. Their issued grants all expired at tick 8.
        db.execute("SELECT operation, packet FROM inbox LIMIT 0")
        db.execute("SELECT operation, action, units FROM bookings LIMIT 0")
        create_access_state(db, False, 8)
    elif version != 1:
        raise ValueError("unsupported review database version")


def host_tick(db):
    origin, last, manual = db.execute("SELECT origin, tick, manual FROM review_clock WHERE id=1").fetchone()
    tick = last if manual else max(last, 4 + (int(time.time()) - origin) // 60)
    if tick != last:
        db.execute("UPDATE review_clock SET tick=? WHERE id=1", (tick,))
    return tick


def advance_clock(store, tick):
    with closing(connect(store, "rw")) as db, db:
        begin_host(db)
        manual, last = db.execute("SELECT manual, tick FROM review_clock WHERE id=1").fetchone()
        if not manual or tick < last:
            raise ValueError("advance requires a manual fixture clock and a nondecreasing tick")
        db.execute("UPDATE review_clock SET tick=? WHERE id=1", (tick,))
        return {"tick": tick}


def revoke(store, operation):
    with closing(connect(store, "rw")) as db, db:
        begin_host(db)
        if db.execute("SELECT 1 FROM inbox WHERE operation=?", (operation,)).fetchone() is None:
            raise ValueError("unknown delivery")
        db.execute("INSERT INTO revoked_opens VALUES (?) ON CONFLICT(operation) DO NOTHING", (operation,))
        return {"operation": operation, "revoked": True}


def lean_gate(request, *args):
    gate = subprocess.run(["lake", "env", "lean", "--run", "ReportReviewGate.lean", *args], cwd=PROJECT,
                          input=json.dumps(request), text=True, encoding="utf8",
                          capture_output=True, timeout=60)
    if gate.returncode:
        raise ValueError("Lean gate failed: " + (gate.stderr or gate.stdout).strip())
    return json.loads(gate.stdout)


def snapshot(db):
    return {"reserved": db.execute("SELECT coalesce(sum(units), 0) FROM bookings").fetchone()[0],
            "deliveries": db.execute("SELECT count(*) FROM inbox").fetchone()[0]}


def submit(store, operation, proposal):
    if not operation.strip():
        raise ValueError("operation must be nonempty")
    with closing(connect(store, "rw")) as db, db:
        begin_host(db)
        before = snapshot(db)
        ledger = [dict(operation=op, action=action, units=units) for op, action, units in
                  db.execute("SELECT operation, action, units FROM bookings ORDER BY operation")]
        while True:
            now = host_tick(db)
            checked = lean_gate(dict(operation=operation, ledger=ledger, proposal=proposal, now=now))
            if now == host_tick(db):
                break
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


def list_deliveries(store):
    with closing(connect(store, "ro")) as db:
        return [dict(operation=op) for op, in db.execute("SELECT operation FROM inbox ORDER BY operation")]


def open_report(store, operation):
    with closing(connect(store, "rw")) as db, db:
        begin_host(db)
        row = db.execute("SELECT json_extract(packet, '$.grant') FROM inbox WHERE operation=?",
                         (operation,)).fetchone()
        if row is None:
            return {"operation": operation, "decision": "noDelivery"}
        grant = json.loads(row[0])
        revoked = db.execute("SELECT 1 FROM revoked_opens WHERE operation=?", (operation,)).fetchone() is not None
        while True:
            now = host_tick(db)
            decision = lean_gate(dict(grant=grant, actor="reviewer", tenant="team-a", resource="report",
                                      now=now, revoked=revoked), "open")
            result = dict(operation=operation, tick=now, decision=decision)
            if decision == "opened":
                packet, = db.execute("SELECT packet FROM inbox WHERE operation=?", (operation,)).fetchone()
                result["packet"] = dict(operation=operation, **json.loads(packet))
            # The write lock orders opens with revocations. Recheck if Lean or the read crossed a tick.
            if host_tick(db) == now:
                return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    for command in ("init", "submit", "inbox", "open", "revoke", "advance"):
        sub = commands.add_parser(command)
        sub.add_argument("store", type=Path)
        if command in ("submit", "open", "revoke"):
            sub.add_argument("operation")
        if command == "submit":
            sub.add_argument("--proposal", type=Path, help="JSON file (default: read JSON from stdin)")
        if command == "init":
            sub.add_argument("--manual-clock", action="store_true", help="use an operator-driven test clock")
        if command == "advance":
            sub.add_argument("tick", type=int)
    args = parser.parse_args()
    if args.command == "init":
        initialize(args.store, args.manual_clock)
        return
    if args.command == "inbox":
        output = list_deliveries(args.store)
    elif args.command == "open":
        output = open_report(args.store, args.operation)
    elif args.command == "advance":
        output = advance_clock(args.store, args.tick)
    elif args.command == "revoke":
        output = revoke(args.store, args.operation)
    else:
        raw = args.proposal.read_bytes() if args.proposal else sys.stdin.buffer.read()
        output = submit(args.store, args.operation, json.loads(raw))
    print(json.dumps(output, indent=2))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, OSError, sqlite3.Error, subprocess.TimeoutExpired) as error:
        sys.exit(str(error))
