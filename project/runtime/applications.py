"""Mediate native, SQL and declarative adapters using a private candidate and one live commit."""
import json
import os
from pathlib import Path
import sqlite3
import subprocess
from tempfile import TemporaryDirectory
from contextlib import closing
import sys

from authority import ENGINE, PROJECT, Runtime, SCHEMA, file_hash
import documents as docs
from records import digest, encode, require

ADAPTERS = PROJECT / "adapters"
sys.path.insert(0, str(ADAPTERS))
import local_site

BIN = PROJECT / ".lake" / "build" / "bin"
CHECKER = BIN / ("adapter_check.exe" if os.name == "nt" else "adapter_check")
IMPLEMENTATION = {"csharp": BIN/"payment-csharp.exe", "sql": ADAPTERS/"payment.sql",
                  "rust": BIN/("site-rust.exe" if os.name == "nt" else "site-rust"),
                  "infrastructure": ADAPTERS/"local_site.py"}
KEYS = ("tenant","subject","attempt","artifact")
COLUMNS = (*KEYS, "effect","payer","payee","units","body")
FIELDS = ("tenant TEXT NOT NULL, subject TEXT NOT NULL, attempt TEXT NOT NULL, artifact TEXT NOT NULL,"
          "effect TEXT NOT NULL, payer TEXT NOT NULL, payee TEXT NOT NULL, units INTEGER NOT NULL, body TEXT NOT NULL")
APP_SCHEMA = f"""
CREATE TABLE IF NOT EXISTS application_events({FIELDS},
    UNIQUE(tenant,subject,effect), FOREIGN KEY(tenant,attempt) REFERENCES jobs(tenant,id)) STRICT;
CREATE VIEW IF NOT EXISTS ledger_entries AS
    SELECT tenant,subject,attempt,payer AS account,-units AS delta FROM application_events WHERE effect='charge'
    UNION ALL SELECT tenant,subject,attempt,payee,units FROM application_events WHERE effect='charge';
CREATE VIEW IF NOT EXISTS active_sites AS
    SELECT tenant,subject,artifact,body FROM application_events WHERE effect='rollout';
"""

def model_row(row):
    return dict(id={k:row[k] for k in KEYS}, **{k:row[k] for k in COLUMNS[len(KEYS):]})

def check_rows(key, intent, rows, phase):
    sample = dict(id=key,intent=intent,rows=[model_row(row) for row in rows])
    p = subprocess.run([str(CHECKER)], input=encode(sample), capture_output=True, timeout=30)
    require(p.returncode == 0 and p.stdout.strip() == b"true", phase+" differs from Lean model")

def normalize(manifest, key, operation):
    adapter = manifest["adapter"]
    if adapter in ("csharp","sql"):
        docs.fields(manifest,"adapter","implementation","transfer")
        require(operation == "payment","adapter operation mismatch")
        transfer = manifest["transfer"]
        docs.fields(transfer,"payer","payee","units")
        for name in ("payer","payee"):
            docs.label(transfer[name])
            require("\0" not in transfer[name], "invalid account identifier")
        require(transfer["payer"] != transfer["payee"] and type(transfer["units"]) is int
                and 0 < transfer["units"] <= 10**9, "invalid transfer")
        return dict(operation=operation,body="",**transfer)
    require(operation == "deployment","adapter operation mismatch")
    if adapter == "rust":
        docs.fields(manifest,"adapter","implementation","content")
        body = manifest["content"]
    else:
        docs.fields(manifest,"adapter","implementation","resource")
        r = manifest["resource"]
        docs.fields(r,"apiVersion","kind","metadata","spec")
        docs.fields(r["metadata"],"name","tenant")
        docs.fields(r["spec"],"content")
        require(r["kind"] == "StaticRoute" and r["apiVersion"] == "assurance.local/v1","unsupported resource")
        require(r["metadata"] == {"tenant":key["tenant"],"name":key["subject"]},"resource target mismatch")
        body = r["spec"]["content"]
    require(isinstance(body,str) and len(body.encode()) <= 16384,"invalid static content")
    require(all(x and x not in (".","..") and "/" not in x and "\\" not in x and "\0" not in x
                for x in (key["tenant"],key["subject"])), "invalid route segment")
    return dict(operation=operation,body=body,payer="",payee="",units=0)

def stage_transfer(directory, adapter, key, intent):
    path = directory/"candidate.db"
    with closing(sqlite3.connect(path)) as db:
        db.execute(f"CREATE TABLE events({FIELDS}) STRICT")
        if adapter == "sql":
            # Both statements are fixed release assets. Values travel as driver parameters.
            with db:
                statement = ""
                for line in IMPLEMENTATION["sql"].read_text(encoding="utf-8-sig").splitlines(True):
                    statement += line
                    if sqlite3.complete_statement(statement):
                        db.execute(statement, dict(**key,**intent))
                        statement = ""
                require(not statement.strip(), "incomplete SQL asset")
    if adapter == "csharp":
        subprocess.run([str(IMPLEMENTATION[adapter]),str(path),*(key[k] for k in KEYS),
                        intent["payer"],intent["payee"],str(intent["units"])],check=True,timeout=30)
    with closing(sqlite3.connect(path.resolve().as_uri()+"?mode=ro",uri=True)) as db:
        db.row_factory = sqlite3.Row
        return [dict(r) for r in db.execute("SELECT * FROM events ORDER BY rowid")]

def stage_route(directory, manifest, key, intent):
    slot = directory/"resource"
    if manifest["adapter"] == "rust":
        source = directory/"input"
        source.write_bytes(intent["body"].encode())
        subprocess.run([str(IMPLEMENTATION["rust"]),str(slot),*(key[k] for k in KEYS),
                        str(source)],check=True,timeout=30)
    else:
        local_site.apply(manifest["resource"],slot,key["attempt"],key["artifact"])
    require({p.name for p in slot.iterdir()} == {*KEYS,"index.html"}, "incomplete or extra route files")
    observed = {k:(slot/k).read_bytes().decode() for k in KEYS}
    return [dict(**observed,effect="rollout",payer="",payee="",units=0,body=(slot/"index.html").read_bytes().decode())]

class Batch:
    def __init__(self, key, intent, rows, identity):
        check_rows(key,intent,rows,"candidate")
        self.key, self.intent, self.rows, self.identity = key,intent,rows,identity

    def publish(self, db, effect):
        row, = [r for r in self.rows if r["effect"] == effect]
        def restrict(action, table, column, database, trigger):
            if trigger or (action in (sqlite3.SQLITE_INSERT,sqlite3.SQLITE_UPDATE,sqlite3.SQLITE_DELETE)
                           and (action != sqlite3.SQLITE_INSERT or table != "application_events")):
                return sqlite3.SQLITE_DENY
            return sqlite3.SQLITE_OK
        db.set_authorizer(restrict)
        try:
            db.execute("INSERT INTO application_events VALUES (?,?,?,?,?,?,?,?,?)",[row[k] for k in COLUMNS])
        finally:
            db.set_authorizer(None)

    def verify_published(self, db):
        rows = db.execute("SELECT * FROM application_events WHERE tenant=? AND attempt=? ORDER BY rowid",
                          (self.key["tenant"],self.key["attempt"])).fetchall()
        check_rows(self.key,self.intent,rows,"live rows")

class ApplicationRuntime(Runtime):
    policy = "assurance-applications/1"
    schema = SCHEMA + APP_SCHEMA

    def __init__(self, path, roots, **options):
        super().__init__(path, roots, **options)
        self.assets = {name:file_hash(p) for name,p in IMPLEMENTATION.items()}
        self.checker_hash = file_hash(CHECKER)
        pins = {**self.assets,"checker":self.checker_hash,"bridge":file_hash(Path(__file__)),
                "authority":file_hash(PROJECT/"runtime/authority.py"),
                "httpReader":file_hash(PROJECT/"adapters/serve.py")}
        self.config = (*self.config[:2],self.policy+"/"+digest(encode(pins)))

    def _load_artifact(self, path, expected):
        with path.open("rb") as f:
            data = f.read(131073)
        require(len(data) <= 131072 and digest(data) == expected,"artifact bytes mismatch")
        return data

    def _stage_application(self, db, document, artifact):
        manifest = json.loads(artifact)
        adapter = manifest["adapter"]
        require(adapter in self.assets and manifest["implementation"] == self.assets[adapter],
                "unapproved adapter identity")
        require(file_hash(IMPLEMENTATION[adapter]) == self.assets[adapter] and
                file_hash(CHECKER) == self.checker_hash, "installed adapter changed")
        body = document["body"]
        t = body["target"]
        require(t["environment"] == "local", "unsupported execution environment")
        key = dict(tenant=t["scope"]["tenant"],subject=t["subject"],attempt=body["id"],artifact=t["scope"]["artifact"])
        intent = normalize(manifest,key,body["operation"])
        with TemporaryDirectory() as d:
            if intent["operation"] == "payment":
                rows = stage_transfer(Path(d),adapter,key,intent)
            else:
                rows = stage_route(Path(d),manifest,key,intent)
        return Batch(key,intent,rows,dict(name=adapter,implementation=self.assets[adapter],
                     profile=self.config[2],theorem="AssuranceRuntime.Adapter.correspondence"))
