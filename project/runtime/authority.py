"""Local live authority service. All managed effects share one serialized SQLite boundary."""
from contextlib import contextmanager
import hashlib
import json
import os
from pathlib import Path
import sqlite3
import subprocess
import time

import documents as docs
from records import digest, encode, require

PROJECT = Path(__file__).resolve().parents[1]
ENGINE = PROJECT / ".lake" / "build" / "bin" / ("assurance_gate.exe" if os.name == "nt" else "assurance_gate")
THEOREM = "AssuranceRuntime.plan_iff"
SCHEMA = """
CREATE TABLE IF NOT EXISTS config(id INTEGER PRIMARY KEY CHECK(id=1), roots TEXT, engine TEXT, policy TEXT);
CREATE TABLE IF NOT EXISTS heads(tenant TEXT PRIMARY KEY, revision INTEGER NOT NULL, hash TEXT NOT NULL,
  envelope BLOB NOT NULL, last_clock INTEGER NOT NULL);
CREATE TABLE IF NOT EXISTS jobs(tenant TEXT, id TEXT, envelope BLOB NOT NULL, hash TEXT NOT NULL,
  decision TEXT NOT NULL, next_check INTEGER, final BLOB, PRIMARY KEY(tenant,id));
CREATE TABLE IF NOT EXISTS deps(tenant TEXT, job TEXT, fact TEXT,
  PRIMARY KEY(tenant,job,fact), FOREIGN KEY(tenant,job) REFERENCES jobs(tenant,id));
CREATE INDEX IF NOT EXISTS reverse_deps ON deps(tenant,fact,job);
CREATE TABLE IF NOT EXISTS changes(tenant TEXT, revision INTEGER, head_hash TEXT, affected BLOB,
  PRIMARY KEY(tenant,revision));
CREATE TABLE IF NOT EXISTS charges(tenant TEXT, subject TEXT, attempt TEXT, proof BLOB NOT NULL,
  PRIMARY KEY(tenant,subject), FOREIGN KEY(tenant,attempt) REFERENCES jobs(tenant,id));
CREATE TABLE IF NOT EXISTS audits(tenant TEXT, subject TEXT, attempt TEXT, proof BLOB NOT NULL,
  PRIMARY KEY(tenant,subject), FOREIGN KEY(tenant,subject) REFERENCES charges(tenant,subject),
  FOREIGN KEY(tenant,attempt) REFERENCES jobs(tenant,id));
CREATE TABLE IF NOT EXISTS rollouts(tenant TEXT, subject TEXT, attempt TEXT, proof BLOB NOT NULL,
  PRIMARY KEY(tenant,subject), FOREIGN KEY(tenant,attempt) REFERENCES jobs(tenant,id));
"""
TABLE = {"charge":"charges", "audit":"audits", "rollout":"rollouts"}


def file_hash(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


@contextmanager
def serialized(db):
    """Share the local authority boundary with adapters on a live evidence connection."""
    require(not db.in_transaction, "nested authority transaction")
    db.execute("BEGIN IMMEDIATE")
    try:
        yield db
        db.commit()
    except BaseException:
        db.rollback()
        raise


class Runtime:
    policy = docs.POLICY
    schema = SCHEMA
    def __init__(self, path, roots, clock=time.time):
        self.path = Path(path)
        self.roots = json.loads(encode(roots))
        self.clock = clock
        self.config = (digest(encode(self.roots)), file_hash(ENGINE), self.policy)

    def _connection(self, mode):
        db = sqlite3.connect(self.path.resolve().as_uri() + "?mode=" + mode, uri=True,
                             isolation_level=None, timeout=120)
        db.row_factory = sqlite3.Row
        db.execute("PRAGMA foreign_keys=ON")
        db.execute("PRAGMA synchronous=FULL")
        return db

    def initialize(self):
        db = self._connection("rwc")
        try:
            db.executescript("BEGIN IMMEDIATE;\n" + self.schema)
            db.execute("INSERT OR IGNORE INTO config VALUES(1,?,?,?)", self.config)
            self._check_config(db)
            docs.validate_roots(self.roots)
            db.commit()
        finally:
            db.close()

    def _check_config(self, db):
        row = db.execute("SELECT roots,engine,policy FROM config WHERE id=1").fetchone()
        require(row and tuple(row) == self.config, "untrusted runtime configuration")

    @contextmanager
    def _transaction(self):
        db = self._connection("rw")
        try:
            with serialized(db):
                self._check_config(db)
                yield db
        finally:
            db.close()  # An exceptional exit rolls back the entire transaction.

    def _now(self, db, tenant):
        now = int(self.clock())
        docs.nat(now)
        row = db.execute("SELECT last_clock FROM heads WHERE tenant=?", (tenant,)).fetchone()
        require(row is None or now >= row[0], "service clock moved backwards")
        db.execute("UPDATE heads SET last_clock=? WHERE tenant=?", (now, tenant))
        return now

    def _current(self, db, tenant):
        row = db.execute("SELECT envelope FROM heads WHERE tenant=?", (tenant,)).fetchone()
        require(row, "missing trusted authority head")
        return docs.head(json.loads(row[0]), self.roots)

    def _evaluate(self, document, head, now):
        h, r = head["body"], document["body"]
        wanted = r["target"]
        grant = h["grants"].get(r["grant"])
        ci = h["evidence"].get(r["ci"])
        dependencies = {"grant:"+r["grant"], "ci:"+r["ci"], "key:"+head["signer"]}
        for record in (document, grant, ci):
            if record:
                dependencies.update(("key:"+record["signer"], "doc:"+record["hash"]))
        windows = [h["window"]] + [a["body"]["window"] for a in (grant, ci) if a]
        dates = [t for w in windows for t in w.values() if t > now]
        next_check = min(dates, default=None)
        if not grant or not ci:
            return [], "missing evidence", dependencies, next_check
        if h["policy"] != self.policy:
            return [], "unsupported policy", dependencies, next_check
        g, c = grant["body"], ci["body"]
        revoked = not dependencies.isdisjoint(h["revoked"])
        inp = dict(wanted=wanted, grant=g["target"], evidence=c["scope"], activeTenant=h["tenant"],
                   activePolicy=h["policy"], activeState=h["state"], operation=r["operation"],
                   allowed=g["effects"], feedTime=h["window"], grantTime=g["window"],
                   evidenceTime=c["window"], now=now, unrevoked=not revoked, passed=c["passed"],
                   authorized=r["authorized"], encrypted=r["encrypted"])
        require(file_hash(ENGINE) == self.config[1], "proof executable changed")
        res = subprocess.run([str(ENGINE)], input=encode(inp), capture_output=True, timeout=30, check=True)
        plan = json.loads(res.stdout)
        if plan is None:
            return [], "revoked" if revoked else "guard denied", dependencies, next_check
        require(plan == (["charge","audit"] if r["operation"] == "payment" else ["rollout"]), "invalid effect plan")
        return plan, "allowed", dependencies, next_check

    def _refresh_job(self, db, document, current, now):
        r = document["body"]
        key = (r["target"]["scope"]["tenant"], r["id"])
        plan, decision, dependencies, due = self._evaluate(document, current, now)
        db.execute("UPDATE jobs SET decision=?,next_check=? WHERE tenant=? AND id=?", (decision,due,*key))
        db.execute("DELETE FROM deps WHERE tenant=? AND job=?", key)
        db.executemany("INSERT INTO deps VALUES(?,?,?)", [(*key,k) for k in sorted(dependencies)])
        return plan, decision

    def publish(self, envelope):
        fresh = docs.head(envelope, self.roots)
        h = fresh["body"]
        tenant = h["tenant"]
        with self._transaction() as db:
            now = self._now(db, tenant)
            oldrow = db.execute("SELECT hash,revision,envelope FROM heads WHERE tenant=?", (tenant,)).fetchone()
            if oldrow and oldrow["hash"] == fresh["hash"]:
                return []
            require(h["window"]["start"] <= now < h["window"]["expiry"], "inactive authority update")
            require(h["revision"] == (oldrow["revision"]+1 if oldrow else 1) and
                    h["previous"] == (oldrow["hash"] if oldrow else None), "authority history mismatch")
            old = docs.head(json.loads(oldrow["envelope"]), self.roots)["body"] if oldrow else None
            pending = set()
            if old:
                require("key:" + fresh["signer"] not in old["revoked"], "authority signer revoked")
                require(set(old["revoked"]) <= set(h["revoked"]), "revocation rollback")
                if any(old[k] != h[k] for k in ("policy","state")) or old["window"]["expiry"] != h["window"]["expiry"]:
                    pending.update(r[0] for r in db.execute("SELECT id FROM jobs WHERE tenant=? AND final IS NULL",(tenant,)))
                facts = set(h["revoked"]) - set(old["revoked"])
                for bucket, prefix in (("grants","grant:"), ("evidence","ci:")):
                    for name in old[bucket].keys() | h[bucket].keys():
                        if old[bucket].get(name) != h[bucket].get(name):
                            facts.add(prefix+name)
                for fact in facts:
                    pending.update(r[0] for r in db.execute("SELECT job FROM deps WHERE tenant=? AND fact=?",(tenant,fact)))
            pending.update(r[0] for r in db.execute("SELECT id FROM jobs WHERE tenant=? AND final IS NULL "
                                                     "AND next_check<=?", (tenant,now)))
            db.execute("INSERT INTO heads VALUES(?,?,?,?,?) ON CONFLICT(tenant) DO UPDATE SET "
                       "revision=excluded.revision,hash=excluded.hash,envelope=excluded.envelope,last_clock=excluded.last_clock",
                       (tenant,h["revision"],fresh["hash"],encode(envelope),now))
            for aid in sorted(pending):
                row = db.execute("SELECT envelope FROM jobs WHERE tenant=? AND id=? AND final IS NULL",(tenant,aid)).fetchone()
                if row:
                    self._refresh_job(db,docs.request(json.loads(row[0]),self.roots),fresh,now)
            db.execute("INSERT INTO changes VALUES(?,?,?,?)",(tenant,h["revision"],fresh["hash"],encode(sorted(pending))))
            return sorted(pending)

    def _job(self, db, env):
        doc = docs.request(env,self.roots)
        r = doc["body"]
        key = (r["target"]["scope"]["tenant"],r["id"])
        old = db.execute("SELECT hash,final FROM jobs WHERE tenant=? AND id=?",key).fetchone()
        if old:
            require(old["hash"] == doc["hash"], "attempt ID conflict")
        else:
            db.execute("INSERT INTO jobs VALUES(?,?,?,?,?,NULL,NULL)",(*key,encode(env),doc["hash"],"pending"))
        return doc, key, json.loads(old["final"]) if old and old["final"] else None

    def prepare(self, env):
        with self._transaction() as db:
            doc,key,prior = self._job(db,env)
            if prior:
                return prior
            current = self._current(db,key[0])
            _,decision = self._refresh_job(db,doc,current,self._now(db,key[0]))
            return dict(decision=decision, revision=current["body"]["revision"])

    def _load_artifact(self, path, expected):
        require(file_hash(path) == expected, "artifact bytes mismatch")

    def _stage_application(self, db, document, artifact):
        return None

    def execute(self, env, artifact):
        with self._transaction() as db:
            doc,key,prior = self._job(db,env)
            if prior:
                return prior
            target = doc["body"]["target"]
            content = self._load_artifact(Path(artifact), target["scope"]["artifact"])
            current = self._current(db,key[0])
            plan, decision = self._refresh_job(db,doc,current,self._now(db,key[0]))
            batch = self._stage_application(db, doc, content) if plan else None
            proofs = []
            # Each adapter receives a fresh decision under the same serialized head.
            # A denial on a later effect rolls back writes from earlier effects.
            for effect in plan:
                now = self._now(db,key[0])
                live,reason,dependencies,next_change = self._evaluate(doc,current,now)
                require(effect in live, "effect denied at boundary: "+reason)
                # The native process may span a validity deadline. The write lock fixes
                # the other inputs until commit, but it does not stop the service clock.
                write_time = self._now(db,key[0])
                require(next_change is not None and write_time < next_change,
                        "effect denied at boundary: validity elapsed during evaluation")
                proof = dict(theorem=THEOREM, engine=self.config[1], policy=self.policy,
                             checkedAt=now, time=write_time,
                             head=current["hash"], revision=current["body"]["revision"], effect=effect,
                             target=target, dependencies=sorted(dependencies))
                table = TABLE[effect]
                if batch is not None:
                    batch.publish(db, effect)
                    proof["adapter"] = batch.identity
                db.execute(f"INSERT INTO {table} VALUES(?,?,?,?)", (key[0],target["subject"],key[1],encode(proof)))
                proofs.append(proof)
            if batch is not None:
                batch.verify_published(db)
            result = dict(tenant=key[0], attempt=key[1], decision=decision, head=current["hash"], effects=proofs)
            db.execute("UPDATE jobs SET final=? WHERE tenant=? AND id=?", (encode(result),*key))
            db.execute("DELETE FROM deps WHERE tenant=? AND job=?",key)
            return result

