"""Rebuild the Lean gate and replay the public refund controls in fresh SQLite stores."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import closing, contextmanager
import json
import os
from pathlib import Path
import sqlite3
import subprocess
import sys
import tempfile
from threading import Event

ROOT = Path(__file__).resolve().parents[2]
PROJECT = ROOT / "project"
GATE = PROJECT / ".lake/build/bin" / ("refund_gate.exe" if os.name == "nt" else "refund_gate")
EVIDENCE = ROOT / "docs/refund-controls.js"
sys.path.insert(0, str(PROJECT / "runtime"))
from refund_receipt import RefundReceipts
from refund_metadata import emission_metadata
from records import read
from verify_receipt import verify


def require(condition, message):
    if not condition:
        raise ValueError(message)


def connect(path, timeout=10):
    db = sqlite3.connect(path, isolation_level=None, timeout=timeout)
    db.execute("PRAGMA foreign_keys = ON")
    return db


def init(path):
    with closing(connect(path)) as db:
        db.executescript("""
            CREATE TABLE capture (id TEXT PRIMARY KEY, amount INTEGER NOT NULL CHECK(amount >= 0)) STRICT;
            CREATE TABLE refund (capture TEXT NOT NULL REFERENCES capture(id), id TEXT NOT NULL,
                units INTEGER NOT NULL CHECK(units > 0), PRIMARY KEY(capture, id)) STRICT;
            INSERT INTO capture VALUES ('sale', 100), ('other', 20);
            CREATE TABLE posting_sequence (capture TEXT PRIMARY KEY, sequence INTEGER NOT NULL) STRICT;
        """)


def rows(db, capture):
    return [dict(id=key, units=units) for key, units in db.execute(
        "SELECT id, units FROM refund WHERE capture = ? ORDER BY rowid", (capture,))]


@contextmanager
def posting(db, capture, key, units, recorder=None):
    # Acquire the writer before the balance read. Keep it until the approved row commits.
    db.execute("BEGIN IMMEDIATE")
    try:
        captured, = db.execute("SELECT amount FROM capture WHERE id = ?", (capture,)).fetchone()
        ledger = rows(db, capture)
        request = dict(id=key, units=units)
        envelope = dict(captured=captured, ledger=list(reversed(ledger)), request=request)
        decision = subprocess.run([GATE], input=json.dumps(envelope) + "\n", text=True,
                                  capture_output=True, check=True, timeout=10).stdout.strip()
        require(decision in ("book", "refuse", "replay"), "Unexpected Lean gate output")
        if decision == "book":
            db.execute("INSERT INTO refund VALUES (?, ?, ?)", (capture, key, units))
        before = sum(row["units"] for row in ledger)
        after = sum(row["units"] for row in rows(db, capture))
        if recorder is not None:
            sequence, = db.execute("""INSERT INTO posting_sequence VALUES (?, 1)
                ON CONFLICT(capture) DO UPDATE SET sequence = sequence + 1 RETURNING sequence""",
                                   (capture,)).fetchone()
            database = db.execute("PRAGMA database_list").fetchone()[2]
        yield dict(id=key, units=units, decision=decision, before=before, after=after)
        db.commit()
    except BaseException:
        db.rollback()
        raise
    if recorder is not None:
        recorder.record(database, sequence, envelope, decision, dict(capture=capture, before=before, after=after))


def submit(db, capture, key, units, recorder=None):
    with posting(db, capture, key, units, recorder) as receipt:
        pass
    return receipt


def snapshot(path, capture="sale"):
    with closing(connect(path)) as db:
        captured, = db.execute("SELECT amount FROM capture WHERE id = ?", (capture,)).fetchone()
        persisted = rows(db, capture)
    total = sum(row["units"] for row in persisted)
    require(total <= captured, "Persisted refunds exceed capture")
    return dict(captured=captured, rows=persisted, total=total, remaining=captured-total)


def race(path, first, second, second_verdict, recorder=None):
    init(path)
    with closing(connect(path)) as db:
        seed = submit(db, "sale", "earlier", 60, recorder)
    require(seed["decision"] == "book", "Opening refund was refused")
    held, busy, observed = Event(), Event(), Event()

    def winner():
        with closing(connect(path)) as db:
            with posting(db, "sale", *first, recorder) as receipt:
                held.set()
                require(busy.wait(10), "Second connection never observed the held writer")
            observed.set()
            return receipt

    def contender():
        require(held.wait(10), "First connection never acquired the writer")
        with closing(connect(path, timeout=0)) as db:
            try:
                submit(db, "sale", *second, recorder)
            except sqlite3.OperationalError as exc:
                if exc.sqlite_errorcode != sqlite3.SQLITE_BUSY:
                    raise
                contention = exc.sqlite_errorname
            else:
                raise ValueError("Second writer entered before the first committed")
            busy.set()
            if recorder is not None:
                require(observed.wait(20), "Independent reader did not finish observing the winning commit")
            db.execute("PRAGMA busy_timeout = 10000")
            return contention, submit(db, "sale", *second, recorder)

    with ThreadPoolExecutor(max_workers=2) as pool:
        one = pool.submit(winner)
        two = pool.submit(contender)
        winner_receipt = one.result()
        contention, contender_receipt = two.result()
    final = snapshot(path)
    require(winner_receipt["decision"] == "book" and contender_receipt["decision"] == second_verdict,
            "Unexpected race decisions")
    require(contender_receipt["before"] == winner_receipt["after"], "Contender saw stale balance")
    expected = [("earlier", 60), first] + ([second] if second_verdict == "book" else [])
    require(final["rows"] == [dict(id=k, units=u) for k, u in expected], "Incorrect committed rows")
    return dict(opening=seed, contention=contention, requests=[winner_receipt, contender_receipt],
                final=final)


def boundaries(path, recorder=None):
    init(path)
    cases = [
        ("sale", "part", 60, "book", 60),
        ("sale", "too-much", 41, "refuse", 60),
        ("sale", "zero", 0, "refuse", 60),
        ("sale", "rest", 40, "book", 100),
        ("sale", "rest", 40, "replay", 100),
        ("sale", "rest", 39, "refuse", 100),
        ("sale", "extra", 1, "refuse", 100),
        ("other", "rest", 5, "book", 5),
    ]
    receipts = []
    with closing(connect(path)) as db:
        for capture, key, units, expected, total in cases:
            receipt = submit(db, capture, key, units, recorder)
            require((receipt["decision"], receipt["after"]) == (expected, total), str(receipt))
            receipts.append(dict(capture=capture, **receipt))
    sale, other = snapshot(path), snapshot(path, "other")
    require(sale["rows"] == [dict(id="part", units=60), dict(id="rest", units=40)]
            and other["rows"] == [dict(id="rest", units=5)], "Wrong rows after retries")
    return dict(requests=receipts, sale=sale, other=other)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--update", action="store_true", help="replace the tutorial snapshot")
    parser.add_argument("--receipts", type=Path, help="fresh directory for signed receipts and public roots")
    args = parser.parse_args()
    subprocess.run(["lake", "build", "refund_gate"], cwd=PROJECT, check=True)
    subprocess.run(["lake", "env", "lean", "Tests/Refunds.lean"], cwd=PROJECT, check=True)
    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory)
        recorder = RefundReceipts(args.receipts or tmp / "receipts", emission_metadata())
        data = dict(races={
            "aFirst": race(tmp / "a.db", ("A", 35), ("B", 25), "refuse", recorder),
            "bFirst": race(tmp / "b.db", ("B", 25), ("A", 35), "refuse", recorder),
            "bothFit": race(tmp / "both.db", ("A", 25), ("B", 15), "book", recorder),
            "sameId": race(tmp / "retry.db", ("A", 35), ("A", 35), "replay", recorder),
        }, boundaries=boundaries(tmp / "controls.db", recorder))
        packets = [p for p in recorder.directory.glob("*.json") if p.name != "roots.json"]
        require(len(packets) == 20, "expected one receipt for each completed request")
        for packet in packets:
            result = verify(read(packet), recorder.roots, GATE)
            require(result["verdict"] == "verified", str(result))
    rendered = "// Generated by examples/partial-refunds/validate.py\nconst refundControls = " + json.dumps(
        data, indent=2) + ";\n"
    if args.update:
        EVIDENCE.write_text(rendered, encoding="utf-8", newline="\n")
    else:
        require(rendered == EVIDENCE.read_text(encoding="utf-8"), "Refund controls differ from tutorial")
    for label, run in data["races"].items():
        print(label, run["contention"], [r["decision"] for r in run["requests"]], run["final"]["total"])
    print("All four contested schedules and eight boundary requests passed.")


if __name__ == "__main__":
    main()
