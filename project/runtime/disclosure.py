"""Semantic egress for a closed, synthetic local receiver. No networking or browser hooks."""
from authority import serialized
from continuation import one, pin, classification
from documents import fields, nat, sha
from evidence_wire import parse
from records import encode, require

SCHEMA = """
CREATE TABLE IF NOT EXISTS disclosures(
 scope TEXT, token TEXT, bucket TEXT, category TEXT, binding TEXT, payload TEXT,
 status TEXT, PRIMARY KEY(scope,token));
CREATE TABLE IF NOT EXISTS received(
 scope TEXT, token TEXT, payload BLOB, PRIMARY KEY(scope,token));
"""
VALUES = {"site": ("east", "west"), "time": ("morning", "evening"), "class": ("review", "draft")}


class Broker:
    def __init__(self, db, scope, current, authorized):
        self.authorized = authorized
        self.db, self.scope, self.current = db, scope, current
        db.executescript(SCHEMA)

    def _gate(self, permit, token, category):
        p = self.current()
        fields(p, "scope", "recipient", "purpose", "redirect", "covered", "observed", "epoch",
               "policy", "ontology", "script", "limit", "window", "now", "label", "allowed")
        fields(permit, "token", "category", "basis", "payload")
        sha(permit["payload"])
        sha(token)
        nat(p["now"])
        nat(p["limit"])
        require(category in VALUES and p["scope"] == self.scope and p["recipient"] == "local-review"
                and p["purpose"] == "review" and not p["redirect"] and
                p["covered"] is True and p["observed"] is True and p["allowed"] is True,
                "uncovered route")
        basis = pin({k: v for k, v in p.items() if k != "now"})
        require(self.authorized(self.scope, pin(permit)) is True and permit["basis"] == basis and permit["token"] == token and
                permit["category"] == category, "stale grant")
        bucket = pin([self.scope, p["recipient"], p["purpose"], p["window"]])
        prior = list(self.db.execute("SELECT token,category FROM disclosures WHERE scope=? AND bucket=?",
                                     (self.scope, bucket)))
        others = [c for k, c in prior if k != token]
        flow = dict(label=classification(p["label"]), purpose=p["purpose"], recipient=p["recipient"],
                    now=p["now"], ceiling=1)
        query = dict(flow=flow, bound=permit["basis"], live=basis, covered=True, authorized=True,
                     known=True, used=len(others), cost=1, budget=p["limit"], categories=[*others,category])
        require(one("release", query), "disclosure held")
        return bucket

    def reserve(self, permit, read):
        token, category = permit["token"], permit["category"]
        with serialized(self.db):
            bucket = self._gate(permit, token, category)
            require(not self.db.execute("SELECT 1 FROM disclosures WHERE scope=? AND token=?",
                                        (self.scope,token)).fetchone(), "duplicate")
            payload = read(category)
            row = parse(payload)
            fields(row, category)
            require(row[category] in VALUES[category] and permit["payload"] == pin(row), "unbound field")
            require(payload == encode(row) and self._gate(permit,token,category) == bucket, "changed acquisition")
            self.db.execute("INSERT INTO disclosures VALUES(?,?,?,?,?,?,'reserved')",
                            (self.scope, token, bucket, category, pin(permit), pin(row)))
            return payload

    def send(self, permit, payload):
        with serialized(self.db):
            token, category = permit["token"], permit["category"]
            row = self.db.execute("SELECT binding,payload,status FROM disclosures WHERE scope=? AND token=?",
                                  (self.scope, token)).fetchone()
            require(row == (pin(permit), pin(parse(payload)), "reserved") and payload == encode(parse(payload)),
                    "wrong reservation")
            self._gate(permit, token, category)
            self.db.execute("INSERT INTO received VALUES(?,?,?)", (self.scope, token, payload))
            self.db.execute("UPDATE disclosures SET status='sent' WHERE scope=? AND token=?", (self.scope, token))

    def reconcile(self, token):
        row = self.db.execute("SELECT a.payload,b.payload FROM disclosures a LEFT JOIN received b "
                              "USING (scope,token) WHERE a.scope=? AND a.token=?", (self.scope, token)).fetchone()
        return "observed" if row and row[1] and pin(parse(row[1])) == row[0] else "unknown"

    def index(self):
        result = {}
        for key, field in self.db.execute("SELECT bucket,category FROM disclosures WHERE scope=?", (self.scope,)):
            result.setdefault(key, set()).add(field)
        return result
