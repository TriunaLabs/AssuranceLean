"""Local registry of checked artifacts and separately revocable uses.

The trusted validator supplies certificates and admitted evidence. Digests
detect accidental changes. They do not authenticate the SQLite writer.
"""
import json
import sqlite3
import subprocess

from records import digest, encode, require
from revalidation import GATE


SCHEMA = """
CREATE TABLE IF NOT EXISTS discovery(
 id TEXT PRIMARY KEY, contract TEXT NOT NULL, profile TEXT NOT NULL,
 identity TEXT NOT NULL, body BLOB NOT NULL);
CREATE INDEX IF NOT EXISTS matches ON discovery(contract, identity);
CREATE TABLE IF NOT EXISTS behavior(
 signature TEXT NOT NULL, discovery TEXT NOT NULL REFERENCES discovery(id),
 PRIMARY KEY(signature,discovery));
CREATE TABLE IF NOT EXISTS application(
 id TEXT PRIMARY KEY, src TEXT NOT NULL REFERENCES discovery(id),
 dst TEXT NOT NULL REFERENCES discovery(id), manifest BLOB NOT NULL,
 proof TEXT, active INTEGER NOT NULL DEFAULT 0);
CREATE TABLE IF NOT EXISTS dependency(
 pin TEXT NOT NULL, application TEXT NOT NULL REFERENCES application(id),
 PRIMARY KEY(pin,application));
CREATE TABLE IF NOT EXISTS checkpoint(
 seq INTEGER PRIMARY KEY, tick INTEGER NOT NULL, body BLOB NOT NULL, hash TEXT NOT NULL);
"""


def connect(path):
    db = sqlite3.connect(path)
    db.execute("PRAGMA foreign_keys=ON")
    db.executescript(SCHEMA)
    return db


def put(db, record):
    body = encode(record)
    key = digest(body)
    identity = record["sql"] if "sql" in record else record["implementation"]
    db.execute("INSERT OR IGNORE INTO discovery VALUES(?,?,?,?,?)",
               (key, record["contract"], record["profile"], digest(encode(identity)), body))
    require(get(db, key) == record, "corrupt discovery")
    if "behavior" in record:
        db.execute("INSERT OR IGNORE INTO behavior VALUES(?,?)", (digest(encode(record["behavior"])), key))
    return key


def get(db, key):
    row = db.execute("SELECT body FROM discovery WHERE id=?", (key,)).fetchone()
    require(row and digest(row[0]) == key, "missing or modified discovery")
    return json.loads(row[0])


def discover(db, workspace, contract, target, sql):
    """Look up other profiles by exact contract and SQL, before using target results."""
    rows = db.execute("SELECT id FROM discovery WHERE contract=? AND identity=? AND profile<>? ORDER BY id",
                      (contract, digest(encode(sql)), target))
    for key, in rows:
        candidate = get(db, key)
        if (candidate["workspace"] == workspace and candidate["profile"] != target
                and candidate["contract"] == contract and "sql" in candidate and candidate["sql"] == sql):
            yield key, candidate


def semantic_candidates(db, workspace, contract, target, behavior):
    """Candidate retrieval only. Never infer a passing result from an index hit."""
    rows = db.execute("SELECT discovery FROM behavior WHERE signature=? ORDER BY discovery",
                      (digest(encode(behavior)),))
    for key, in rows:
        item = get(db, key)
        if (item["workspace"] == workspace and item["profile"] != target
                and item["contract"] == contract and item["behavior"] == behavior):
            yield key, item


def propose_semantic(db, src, dst, pins):
    a, b = get(db, src), get(db, dst)
    require(a["profile"] != b["profile"] and a["implementation"] != b["implementation"]
            and a["behavior"] and all(a[k] == b[k] for k in ("workspace", "contract", "behavior")),
            "incompatible semantic transfer")
    return _stage(db, src, dst, pins)


def propose(db, src, dst, pins):
    a, b = get(db, src), get(db, dst)
    require("sql" in a and "sql" in b and a["profile"] != b["profile"]
            and all(a[k] == b[k] for k in ("workspace", "contract", "sql")),
            "incompatible application")
    return _stage(db, src, dst, pins)


def _stage(db, src, dst, pins):
    require(pins and len(pins) == len(set(pins)), "invalid dependency list")
    key = digest(encode([src, dst, pins]))
    db.execute("INSERT INTO application(id,src,dst,manifest) VALUES(?,?,?,?)", (key, src, dst, encode(pins)))
    db.executemany("INSERT INTO dependency VALUES(?,?)", [(p, key) for p in pins])
    return key


def latest(db):
    row = db.execute("SELECT hash,body FROM checkpoint ORDER BY seq DESC LIMIT 1").fetchone()
    if row is None:
        return dict(tick=0, facts=[], states={}, active=[])
    require(row[0] == digest(row[1]), "modified checkpoint")
    return json.loads(row[1])


def advance(db, tick, arrivals, pins):
    """Append facts and revalidate only dependent uses at changed pin statuses.
    The caller holds a transaction. A restart can advance past a missed expiry.
    """
    previous = latest(db)
    require(tick >= previous["tick"], "clock moved backwards")
    facts = previous["facts"].copy()
    for kind, pin, start, expiry in arrivals:
        facts.append(dict(seq=len(facts)+1, pin=pin, kind=kind, start=start, expiry=expiry))
    keys = sorted(pins)
    require(all(digest(encode(pins[k])) == k for k in keys), "dependency identity changed")
    query = dict(cutoff=len(facts), atTime=tick, facts=facts, policies=[[[pins[k]]] for k in keys])
    proc = subprocess.run([str(GATE)], input=encode(query) + b"\n", capture_output=True, check=True, timeout=60)
    states = {k: row["states"][0][0] for k, row in zip(keys, json.loads(proc.stdout), strict=True)}
    changed = {k for k in states if previous["states"].get(k) != states[k]}
    require(set(previous["states"]) <= set(states), "dependency removed without retirement")
    active = set(previous["active"])
    touched = {key for pin in changed for key, in db.execute(
        "SELECT application FROM dependency WHERE pin=?", (pin,))}
    for key in sorted(touched):
        src, dst, body = db.execute("SELECT src,dst,manifest FROM application WHERE id=?", (key,)).fetchone()
        manifest = json.loads(body)
        require(digest(encode([src, dst, manifest])) == key, "modified application")
        if all(states[p] == "supported" for p in manifest):
            active.add(key)
        else:
            active.discard(key)
        db.execute("UPDATE application SET active=? WHERE id=?", (int(key in active), key))
    old = set(previous["active"])
    result = dict(tick=tick, facts=facts, states=states, active=sorted(active), touched=sorted(touched),
                  reopened=sorted(old-active), restored=sorted(active-old))
    data = encode(result)
    db.execute("INSERT INTO checkpoint(tick,body,hash) VALUES(?,?,?)", (tick, data, digest(data)))
    return result


def eligible(db, key, tick):
    """No application is usable until both the transfer proof and current pins pass."""
    row = db.execute("SELECT src,dst,manifest,proof,active FROM application WHERE id=?", (key,)).fetchone()
    require(row, "unknown application")
    src, dst, body, proof, active = row
    if not proof or not active:
        return False
    pins = json.loads(body)
    require(digest(encode([src, dst, pins])) == key, "modified binding")
    get(db, src)
    get(db, dst)
    state = latest(db)
    return (state["tick"] == tick and key in state["active"]
            and all(state["states"][p] == "supported" for p in pins))
