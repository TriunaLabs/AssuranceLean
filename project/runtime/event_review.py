"""Synthetic review implementation. Each transaction appends one event.
Project the current state from the stream, with no mutable head, copy or receipt tables.
"""
from contextlib import contextmanager
from dataclasses import asdict, dataclass
import json
import secrets
import sqlite3

from records import digest, encode, require


@dataclass(frozen=True)
class Policy:
    vetoes: tuple
    immediate: bool

    def accepts(self, epoch, ticket, phase, spent):
        if ticket is None:
            return False
        blockers = dict(moved=epoch != ticket, later=epoch != 0, spent=spent,
                        approved=phase == "approved", reopened=phase == "reopened")
        return not any(blockers[k] for k in self.vetoes)

    def publish(self, phase, valid):
        return "reopened" if self.immediate and not valid else phase


@contextmanager
def connect(path, *, initialize=False):
    uri = path.resolve().as_uri() + ("?mode=rwc" if initialize else "?mode=rw")
    db = sqlite3.connect(uri, uri=True, isolation_level=None, timeout=30)
    try:
        if initialize:
            db.execute("PRAGMA journal_mode=WAL")
            db.execute("CREATE TABLE tx_log(stream TEXT, position INTEGER, event BLOB NOT NULL,"
                       " PRIMARY KEY(stream,position))")
        db.execute("PRAGMA synchronous=FULL")
        yield db
    finally:
        db.close()


class Stream:
    def __init__(self, db, scope, episode, policy):
        self.db, self.policy = db, policy
        self.key = digest(encode([asdict(scope), episode]))

    def events(self):
        rows = self.db.execute("SELECT position,event FROM tx_log WHERE stream=? ORDER BY position", (self.key,))
        result = []
        for i, (position, data) in enumerate(rows):
            require(position == i, "gap in event stream")
            result.append(json.loads(data))
        return result

    @staticmethod
    def project(events):
        copies, receipt, phase, epoch = {}, None, "pending", 0
        for i, e in enumerate(events):
            action = e["action"]
            if action == "create":
                require(i == 0, "duplicate creation")
                data = e["data"]
            elif action == "read":
                if e["key"]:
                    copies[e["actor"]] = epoch
                else:
                    copies.pop(e["actor"], None)
            elif action == "commit":
                if e["consume"]:
                    issued = copies.pop(e["actor"])
                    if e["won"]:
                        receipt, phase = [e["actor"], issued], "approved"
            elif action == "publish":
                epoch += 1
                data, phase = e["data"], e["phase"]
            elif action == "notify":
                phase = e["phase"]
            elif action == "reconsider":
                if e["accepted"]:
                    epoch += 1
                    phase, copies = "pending", {}
            else:
                raise ValueError("bad event")
        return dict(phase=phase, revision=epoch, data=data, copies=copies, receipt=receipt)

    @staticmethod
    def supported(initial, data):
        x, y = data["left"], data["right"]
        return bool(x and y and x[0] == y[0] and [x[1], y[1]] == initial["expected"]
                    and initial["start"] <= data["tick"] < initial["expiry"])

    def append(self, action, decide, actor=None):
        self.db.execute("BEGIN IMMEDIATE")
        try:
            past = self.events()
            require(bool(past) == (action != "create"), "wrong stream state")
            event, reply = decide(past, self.project(past) if past else None)
            payload = encode(dict(action=action, actor=actor, **event))
            self.db.execute("INSERT INTO tx_log VALUES(?,?,?)", (self.key, len(past), payload))
            self.db.commit()
            return reply
        except BaseException:
            self.db.rollback()
            raise

    def create(self, expected, left, right, *, start, expiry):
        opening = dict(expected=list(expected), start=start, expiry=expiry,
                       data=dict(left=left, right=right, tick=start))
        require(self.supported(opening, opening["data"]), "unsupported ticket")
        self.append("create", lambda *_: (opening, None))

    def read(self, actor):
        def decide(past, state):
            ok = state["phase"] == "pending" and self.supported(past[0], state["data"])
            token = secrets.token_hex(32) if ok else None
            return dict(key=digest(token.encode()) if token else None), token
        return self.append("read", decide, actor)

    def commit(self, actor, token):
        def decide(past, state):
            key = next((e["key"] for e in reversed(past) if e["action"] == "read" and e["actor"] == actor), None)
            consume = bool(token and actor in state["copies"] and key == digest(token.encode()))
            allowed = consume and self.policy.accepts(state["revision"], state["copies"][actor],
                                                      state["phase"], state["receipt"] is not None)
            return dict(consume=consume, won=allowed), allowed
        return self.append("commit", decide, actor)

    def publish(self, expected_revision, **data):
        def decide(past, state):
            require(expected_revision == state["revision"] and data["tick"] >= state["data"]["tick"],
                    "invalid publication")
            phase = self.policy.publish(state["phase"], self.supported(past[0], data))
            return dict(phase=phase, data=data), expected_revision + 1
        return self.append("publish", decide)

    def reconsider(self, expected_revision):
        def decide(past, state):
            ok = (state["revision"] == expected_revision and state["phase"] == "approved"
                  and state["receipt"] is not None and self.supported(past[0], state["data"]))
            return dict(accepted=ok), ok
        return self.append("reconsider", decide)

    def notify(self):
        def decide(past, state):
            ok = self.supported(past[0], state["data"])
            return dict(phase=state["phase"] if ok else "reopened"), None
        return self.append("notify", decide)

    def snapshot(self):
        return self.project(self.events())

    def history(self):
        events = self.events()
        return [dict(action=e["action"], actor=e["actor"], state=self.project(events[:i+1]))
                for i, e in enumerate(events)]
