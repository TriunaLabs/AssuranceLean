"""Discover the smallest stream policy reproducing a measured SQL decision table."""
from contextlib import closing
from itertools import combinations, product
import sqlite3

from event_review import Policy
from records import require
from transactional_review import SCHEMA

PHASES = ("pending", "approved", "reopened")
COPIES = ((0, None), (0, 0), (1, 0), (1, 1), (2, 1), (2, 2))
COMMITS = tuple(product(COPIES, PHASES, (False, True)))
PUBLICATIONS = tuple(product(PHASES, (False, True)))
BLOCKERS = ("moved", "later", "spent", "approved", "reopened")


def measure(sql):
    """Probe SQL in isolation, even at phase/receipt combinations masked by the normal workflow."""
    insert, update = sql
    with closing(sqlite3.connect(":memory:")) as db:
        db.executescript(SCHEMA)
        db.execute("PRAGMA foreign_keys=ON")
        db.execute("INSERT INTO tx_case VALUES('x',X'00','test',X'00',0,'pending')")
        db.executemany("INSERT INTO tx_version VALUES('x',?,X'00')", [(0,), (1,), (2,)])
        outcomes = []
        for (epoch, ticket), phase, spent in COMMITS:
            db.execute("DELETE FROM tx_copy")
            db.execute("DELETE FROM tx_receipt")
            db.execute("UPDATE tx_case SET phase=?,current=?", (phase, epoch))
            if ticket is not None:
                db.execute("INSERT INTO tx_copy VALUES('x','alice',?,'key')", (ticket,))
            before = ("bob", 0) if spent else None
            if spent:
                db.execute("INSERT INTO tx_receipt VALUES('x','bob',0)")
            won = db.execute(insert, ("x", "alice", "key")).rowcount == 1
            after = db.execute("SELECT actor,revision FROM tx_receipt WHERE id='x'").fetchone()
            require(after == (("alice", ticket) if won else before), "unexpected receipt transition")
            outcomes.append(won)
        for phase, valid in PUBLICATIONS:
            db.execute("UPDATE tx_case SET phase=?,current=0", (phase,))
            db.execute(update, (1, phase if valid else "reopened", "x"))
            seq, result = db.execute("SELECT current,phase FROM tx_case WHERE id='x'").fetchone()
            require(seq == 1 and result in {phase, "reopened"}, "unexpected head transition")
            outcomes.append(result == "reopened")
    return tuple(outcomes)


def signature(policy):
    return tuple(policy.accepts(epoch, ticket, phase, spent)
                 for (epoch, ticket), phase, spent in COMMITS) + tuple(
                     policy.publish(phase, valid) == "reopened" for phase, valid in PUBLICATIONS)


def catalog():
    """Choose the first smallest veto set in declaration order. Never match a partial table."""
    result = {}
    for n in range(len(BLOCKERS)+1):
        for vetoes in combinations(BLOCKERS, n):
            for immediate in (False, True):
                p = Policy(vetoes, immediate)
                result.setdefault(signature(p), p)
    return result
