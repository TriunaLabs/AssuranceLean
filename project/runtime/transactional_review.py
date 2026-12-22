"""A local SQLite implementation of one review episode over two joined records.

Scope and actor identities and the logical clock come from a trusted adapter.
Use a separate connection per worker. This is not the signed ReviewDesk API.
"""
from contextlib import contextmanager
from dataclasses import asdict
import json
from pathlib import Path
import secrets
import sqlite3

from documents import label, nat
from records import digest, encode, require
from revalidation import Scope


SCHEMA = """
CREATE TABLE IF NOT EXISTS tx_case(
 id TEXT PRIMARY KEY, scope BLOB NOT NULL, episode TEXT NOT NULL, claim BLOB NOT NULL,
 current INTEGER NOT NULL, phase TEXT NOT NULL CHECK(phase IN ('pending','approved','reopened')),
 UNIQUE(scope,episode),
 FOREIGN KEY(id,current) REFERENCES tx_version(id,revision) DEFERRABLE INITIALLY DEFERRED);
CREATE TABLE IF NOT EXISTS tx_version(
 id TEXT NOT NULL REFERENCES tx_case(id), revision INTEGER NOT NULL CHECK(revision>=0),
 data BLOB NOT NULL, PRIMARY KEY(id,revision));
CREATE TABLE IF NOT EXISTS tx_copy(
 id TEXT NOT NULL, actor TEXT NOT NULL, revision INTEGER NOT NULL, token_hash TEXT NOT NULL,
 PRIMARY KEY(id,actor), FOREIGN KEY(id,revision) REFERENCES tx_version(id,revision));
CREATE TABLE IF NOT EXISTS tx_receipt(
 id TEXT PRIMARY KEY, actor TEXT NOT NULL, revision INTEGER NOT NULL,
 FOREIGN KEY(id,revision) REFERENCES tx_version(id,revision));
CREATE TABLE IF NOT EXISTS tx_log(
 id TEXT NOT NULL REFERENCES tx_case(id), seq INTEGER NOT NULL, action TEXT NOT NULL,
 actor TEXT, state BLOB NOT NULL, PRIMARY KEY(id,seq));
"""


@contextmanager
def connect(path: Path, *, initialize=False):
    """Only initialization may create a new file."""
    uri = path.resolve().as_uri() + ("?mode=rwc" if initialize else "?mode=rw")
    db = sqlite3.connect(uri, uri=True, timeout=30, isolation_level=None)
    try:
        db.execute("PRAGMA foreign_keys=ON")
        if initialize:
            require(db.execute("PRAGMA journal_mode=WAL").fetchone()[0] == "wal", "WAL unavailable")
            db.executescript(SCHEMA)
        db.execute("PRAGMA synchronous=FULL")
        yield db
    finally:
        db.close()


def _record(pair):
    if pair is None:
        return None
    require(isinstance(pair, (tuple, list)) and len(pair) == 2, "expected key and value")
    for v in pair:
        nat(v)
    return list(pair)


def _supported(claim, data):
    left, right = data["left"], data["right"]
    return bool(left and right and claim["start"] <= data["tick"] < claim["expiry"]
                and left[0] == right[0] and [left[1], right[1]] == claim["values"])


class ReviewStore:
    def __init__(self, db, scope: Scope, episode: str):
        require(isinstance(scope, Scope), "missing review scope")
        label(episode)
        self.db, self.scope, self.episode = db, scope, episode
        self.id = digest(encode([asdict(scope), episode]))

    @contextmanager
    def _transaction(self, write=True):
        require(not self.db.in_transaction, "unexpected outer transaction")
        self.db.execute("BEGIN IMMEDIATE" if write else "BEGIN")
        try:
            yield
            self.db.commit()
        except BaseException:
            self.db.rollback()
            raise

    def create(self, expected, left, right, *, start, expiry):
        """Open a new, initially supported episode. Never recycle a spent ticket."""
        nat(start)
        nat(expiry)
        claim = dict(values=_record(expected), start=start, expiry=expiry)
        data = dict(left=_record(left), right=_record(right), tick=start)
        require(_supported(claim, data), "missing initial support")
        with self._transaction():
            self.db.execute("INSERT INTO tx_case VALUES(?,?,?,?,0,'pending')",
                            (self.id, encode(asdict(self.scope)), self.episode, encode(claim)))
            self.db.execute("INSERT INTO tx_version VALUES(?,0,?)", (self.id, encode(data)))
            self._log("create")

    def _head(self):
        row = self.db.execute(
            "SELECT claim,current,phase,data FROM tx_case c JOIN tx_version v "
            "ON c.id=v.id AND c.current=v.revision WHERE c.id=?", (self.id,)).fetchone()
        require(row is not None, "unknown episode")
        return json.loads(row[0]), row[1], row[2], json.loads(row[3])

    def _state(self):
        _, revision, phase, data = self._head()
        copies = dict(self.db.execute("SELECT actor,revision FROM tx_copy WHERE id=?", (self.id,)))
        receipt = self.db.execute("SELECT actor,revision FROM tx_receipt WHERE id=?", (self.id,)).fetchone()
        return dict(revision=revision, phase=phase, data=data, copies=copies,
                    receipt=list(receipt) if receipt else None)

    def _log(self, action, actor=None):
        self.db.execute("INSERT INTO tx_log SELECT ?,COALESCE(MAX(seq),-1)+1,?,?,? FROM tx_log WHERE id=?",
                        (self.id, action, actor, encode(self._state()), self.id))

    def snapshot(self):
        with self._transaction(write=False):
            return self._state()

    def history(self):
        """Check the durable log against stored revisions and the live head after restart."""
        with self._transaction(write=False):
            rows = self.db.execute("SELECT seq,action,actor,state FROM tx_log WHERE id=? ORDER BY seq", (self.id,))
            events = [dict(seq=i, action=a, actor=r, state=json.loads(s)) for i, a, r, s in rows]
            versions = dict(self.db.execute("SELECT revision,data FROM tx_version WHERE id=?", (self.id,)))
            require(events and events[-1]["state"] == self._state(), "log does not match head")
            for i, event in enumerate(events):
                state = event["state"]
                require(i == event["seq"] and encode(state["data"]) == versions.get(state["revision"]),
                        "missing sequence or changed data")
            return events

    def read(self, actor):
        """Persist a reviewer-specific copy so it can be consumed across connections."""
        label(actor)
        with self._transaction():
            claim, revision, phase, data = self._head()
            self.db.execute("DELETE FROM tx_copy WHERE id=? AND actor=?", (self.id, actor))
            token = None
            if phase == "pending" and _supported(claim, data):
                token = secrets.token_hex(32)
                self.db.execute("INSERT INTO tx_copy VALUES(?,?,?,?)",
                                (self.id, actor, revision, digest(token.encode())))
            self._log("read", actor)
            return token

    def commit(self, actor, token):
        """Return True only for the transaction that issued the sole durable receipt."""
        label(actor)
        if token is not None:
            label(token)
        key = digest(token.encode()) if token is not None else None
        with self._transaction():
            written = self.db.execute(
                "INSERT INTO tx_receipt SELECT c.id,k.actor,k.revision FROM tx_case c "
                "JOIN tx_copy k ON c.id=k.id AND c.current=k.revision "
                "WHERE c.id=? AND k.actor=? AND k.token_hash=? AND c.phase='pending' "
                "ON CONFLICT(id) DO NOTHING", (self.id, actor, key)).rowcount
            self.db.execute("DELETE FROM tx_copy WHERE id=? AND actor=? AND token_hash=?", (self.id, actor, key))
            if written:
                self.db.execute("UPDATE tx_case SET phase='approved' WHERE id=?", (self.id,))
            self._log("commit", actor)
            return written == 1

    def publish(self, expected_revision, *, left, right, tick):
        """Replace a complete observation pair at a specified revision and logical time."""
        nat(expected_revision)
        nat(tick)
        data = dict(left=_record(left), right=_record(right), tick=tick)
        with self._transaction():
            claim, revision, phase, old = self._head()
            require(revision == expected_revision, "stale writer")
            require(tick >= old["tick"], "clock moved backwards")
            self.db.execute("INSERT INTO tx_version VALUES(?,?,?)", (self.id, revision + 1, encode(data)))
            if not _supported(claim, data):
                phase = "reopened"
            self.db.execute("UPDATE tx_case SET current=?,phase=? WHERE id=?", (revision + 1, phase, self.id))
            self._log("publish")
            return revision + 1

    def reconsider(self, expected_revision):
        """Return a supported approval to pending, retaining its unique receipt."""
        nat(expected_revision)
        with self._transaction():
            claim, revision, phase, data = self._head()
            ok = (revision == expected_revision and phase == "approved" and _supported(claim, data)
                  and self.db.execute("SELECT 1 FROM tx_receipt WHERE id=?", (self.id,)).fetchone() is not None)
            if ok:
                self.db.execute("INSERT INTO tx_version VALUES(?,?,?)", (self.id, revision+1, encode(data)))
                self.db.execute("DELETE FROM tx_copy WHERE id=?", (self.id,))
                self.db.execute("UPDATE tx_case SET current=?,phase='pending' WHERE id=?", (revision+1, self.id))
            self._log("reconsider")
            return ok

    def notify(self):
        """An out-of-band notification is optional and always consults the latest revision."""
        with self._transaction():
            claim, _, _, data = self._head()
            if not _supported(claim, data):
                self.db.execute("UPDATE tx_case SET phase='reopened' WHERE id=?", (self.id,))
            self._log("notify")
