"""Record signed operational decisions and query the effect of later evidence corrections."""
import argparse
from contextlib import closing
import json
import os
from pathlib import Path
import sqlite3
import subprocess

from documents import fields, label, nat, sha, validate_roots
from records import digest, encode, read, require, verified_with_signer

ENGINE = Path(__file__).resolve().parents[1] / ".lake/build/bin" / ("case_history.exe" if os.name == "nt" else "case_history")
MEDIA = "application/vnd.assurance.case.{}.v1+json"
POLICY = "case-review/1"
SCHEMA = """
CREATE TABLE IF NOT EXISTS config(id INTEGER PRIMARY KEY CHECK(id=1), roots TEXT, engine TEXT);
CREATE TABLE IF NOT EXISTS events(seq INTEGER PRIMARY KEY, kind TEXT NOT NULL, tenant TEXT NOT NULL,
    id TEXT NOT NULL, packet BLOB NOT NULL, result BLOB NOT NULL, UNIQUE(kind, tenant, id));
CREATE TABLE IF NOT EXISTS uses(tenant TEXT, revision TEXT, tick INTEGER, seq INTEGER REFERENCES events(seq),
    PRIMARY KEY(tenant,revision,tick,seq));
"""


def gate(action, data):
    out = subprocess.run([ENGINE, action], input=encode(data), capture_output=True, check=True, timeout=30)
    return json.loads(out.stdout)


class Ledger:
    def __init__(self, db, tenants):
        self.db, self.tenants = db, tenants
        for tenant, roots in tenants.items():
            label(tenant)
            validate_roots(roots)
        db.execute("PRAGMA foreign_keys=ON")
        db.executescript(SCHEMA)
        self.engine = digest(ENGINE.read_bytes())
        pins = (digest(encode(tenants)), self.engine)
        with db:
            db.execute("INSERT OR IGNORE INTO config VALUES(1,?,?)", pins)
            require(db.execute("SELECT roots,engine FROM config").fetchone() == pins, "ledger trust or engine pin changed")

    def signed(self, tenant, packet, role, kind):
        label(tenant)
        require(tenant in self.tenants, "unknown tenant")
        doc, _ = verified_with_signer(packet, self.tenants[tenant], role, MEDIA.format(kind))
        require(doc["tenant"] == tenant, "signed tenant mismatch")
        return doc

    def input(self, tenant, packet, seq):
        fields(packet, "request", "approval", "measurement", "certificate")
        req = self.signed(tenant, packet["request"], "service", "request")
        fields(req, "id", "tenant", "subject", "workflow", "decidedAt", "approval")
        label(req["id"])
        label(req["subject"])
        nat(req["decidedAt"])
        sha(req["approval"])
        data = dict(req, sequence=seq)
        for name, role in [("approval", "issuer"), ("measurement", "ci"), ("certificate", "authority")]:
            data[name + "Hash"] = digest(encode(packet[name]))
            data[name] = self.signed(tenant, packet[name], role, name)
        require(req["approval"] == data["approvalHash"], "request binds a different approval")
        nat(data["measurement"]["measuredAt"])
        data["notices"] = self.notices(tenant, seq - 1)
        return data

    def notices(self, tenant, cutoff):
        rows = self.db.execute("SELECT seq,result FROM events WHERE kind='correction' AND tenant=? AND seq<=? ORDER BY seq",
                               (tenant, cutoff))
        return [dict(sequence=seq, correction=json.loads(result)["correction"]) for seq, result in rows]

    def horizon(self):
        return self.db.execute("SELECT coalesce(max(seq),0) FROM events").fetchone()[0]

    @staticmethod
    def review_id(notice, decision):
        # Unambiguous even when human-assigned IDs contain punctuation.
        return digest(encode([notice, decision]))

    def disposition(self, tenant, packet, seq):
        body = self.signed(tenant, packet, "issuer", "disposition")
        fields(body, "tenant", "notice", "decision", "noticeHash", "decisionHash", "outcome", "reason")
        notice, decision = body["notice"], body["decision"]
        for value in (notice, decision, body["reason"]):
            label(value)
        require(body["reason"].strip(), "review requires a reason")
        require(body["outcome"] in ("upheld", "setAside"), "unknown review outcome")
        for kind, identifier, field in (("correction", notice, "noticeHash"), ("decision", decision, "decisionHash")):
            _, original, _ = self.event(kind, tenant, identifier)
            require(body[field] == digest(encode(original)), "review evidence binding mismatch")
        require(any(hit["id"] == decision for hit in self.impact(tenant, notice)), "decision outside notice impact")
        return self.review_id(notice, decision), dict(body, sequence=seq, signer=self.tenants[tenant]["keys"]["issuer"]["id"])

    def record(self, kind, tenant, packet):
        with self.db:
            self.db.execute("BEGIN IMMEDIATE")
            seq = self.horizon() + 1
            if kind == "correction":
                body = self.signed(tenant, packet, "authority", "correction")
                fields(body, "tenant", "id", "revision", "since", "stop", "reason")
                label(body["id"])
                label(body["reason"])
                sha(body["revision"])
                nat(body["since"])
                if body["stop"] is not None:
                    nat(body["stop"])
                    require(body["since"] < body["stop"], "empty correction interval")
                identifier = body["id"]
                result = dict(correction={k: body[k] for k in ("tenant", "revision", "since", "stop")},
                              reason=body["reason"], sequence=seq)
            elif kind == "disposition":
                identifier, result = self.disposition(tenant, packet, seq)
            else:
                require(kind == "decision", "unknown event kind")
                data = self.input(tenant, packet, seq)
                identifier = data["id"]
            blob = encode(packet)
            old = self.db.execute("SELECT packet,result FROM events WHERE kind=? AND tenant=? AND id=?",
                                  (kind, tenant, identifier)).fetchone()
            if old:
                require(old[0] == blob, "conflicting event ID")
                return json.loads(old[1])
            if kind == "decision":
                result = gate("assess", data)
            self.db.execute("INSERT INTO events VALUES(?,?,?,?,?,?)", (seq, kind, tenant, identifier, blob, encode(result)))
            if kind == "decision" and result["accepted"]:
                self.db.executemany("INSERT OR IGNORE INTO uses VALUES(?,?,?,?)",
                    [(tenant, use["revision"], use["tick"], seq) for path in result["receipt"]["paths"] for use in path])
            return result

    def event(self, kind, tenant, identifier):
        row = self.db.execute("SELECT seq,packet,result FROM events WHERE kind=? AND tenant=? AND id=?",
                              (kind, tenant, identifier)).fetchone()
        if not row:
            raise KeyError((kind, tenant, identifier))
        return row[0], json.loads(row[1]), json.loads(row[2])

    def impact(self, tenant, identifier):
        seq, _, result = self.event("correction", tenant, identifier)
        correction = result["correction"]
        query = """SELECT result FROM events WHERE seq IN
            (SELECT seq FROM uses WHERE tenant=? AND revision=? AND seq<? AND tick>=?"""
        params = [tenant, correction["revision"], seq, correction["since"]]
        if correction["stop"] is not None:
            query += " AND tick<?"
            params.append(correction["stop"])
        rows = self.db.execute(query + ") ORDER BY seq", params)
        receipts = [json.loads(row[0])["receipt"] for row in rows]
        return gate("impact", dict(correction=correction, cutoff=seq-1, receipts=receipts))

    def explain(self, tenant, identifier, cutoff=None):
        seq, packet, original = self.event("decision", tenant, identifier)
        horizon = self.horizon()
        cutoff = horizon if cutoff is None else cutoff
        require(0 <= cutoff <= horizon, "unknown ledger cutoff")
        if cutoff < seq:
            return dict(status="notRecorded", asOf=cutoff)
        # Replay under precisely the evidence and notices known at original acceptance.
        data = self.input(tenant, packet, seq)
        require(gate("assess", data) == original, "historical replay differs from the stored receipt")
        reasons = gate("as-of", dict(receipt=original["receipt"], cutoff=cutoff,
                                     notices=self.notices(tenant, cutoff)))
        changes = []
        for reason in reasons:
            identifier, raw = self.db.execute("SELECT id,result FROM events WHERE seq=?", (reason["sequence"],)).fetchone()
            changes.append(dict(id=identifier, reason=json.loads(raw)["reason"], **reason))
        status = ("needsReview" if changes else "supported") if original["accepted"] else "refused"
        return dict(asOf=cutoff, status=status, policy=POLICY, engine=self.engine, original=original,
                    workflow=data["workflow"], subject=data["subject"], decidedAt=data["decidedAt"],
                    signers={name: env["signatures"][0]["keyid"] for name, env in packet.items()},
                    evidence={k:data[k] for k in ("approval","measurement","certificate")}, corrections=changes)

    def reviews(self, tenant, notice, cutoff=None):
        require(tenant in self.tenants, "unknown tenant")
        horizon = self.horizon()
        cutoff = horizon if cutoff is None else cutoff
        require(0 <= cutoff <= horizon, "unknown ledger cutoff")
        notice_row = self.db.execute("SELECT packet FROM events WHERE kind='correction' AND tenant=? AND id=? AND seq<=?",
                                     (tenant, notice, cutoff)).fetchone()
        if notice_row is None:
            return dict(status="notRecorded", tenant=tenant, notice=notice, asOf=cutoff)
        reviews = []
        for hit in self.impact(tenant, notice):
            decision = hit["id"]
            row = self.db.execute("SELECT result FROM events WHERE kind='disposition' AND tenant=? AND id=? AND seq<=?",
                                  (tenant, self.review_id(notice, decision), cutoff)).fetchone()
            _, packet, _ = self.event("decision", tenant, decision)
            reviews.append(dict(decision=decision, decisionHash=digest(encode(packet)), status="reviewed" if row else "open",
                                disposition=json.loads(row[0]) if row else None))
        return dict(status="recorded", tenant=tenant, notice=notice, noticeHash=digest(notice_row[0]), asOf=cutoff,
                    openCount=sum(r["status"] == "open" for r in reviews), reviews=reviews)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("database", type=Path)
    parser.add_argument("roots", type=Path)
    sub = parser.add_subparsers(dest="action", required=True)
    for action in ("decision", "correction", "disposition", "impact", "explain", "reviews"):
        p = sub.add_parser(action)
        p.add_argument("tenant")
        if action in ("decision", "correction", "disposition"):
            p.add_argument("packet", type=Path)
        else:
            p.add_argument("id")
        if action in ("explain", "reviews"):
            p.add_argument("--as-of", type=int)
    args = parser.parse_args()
    with closing(sqlite3.connect(args.database)) as db:
        ledger = Ledger(db, read(args.roots))
        if args.action == "explain":
            value = ledger.explain(args.tenant, args.id, args.as_of)
        elif args.action == "reviews":
            value = ledger.reviews(args.tenant, args.id, args.as_of)
        elif args.action == "impact":
            value = ledger.impact(args.tenant, args.id)
        else:
            value = ledger.record(args.action, args.tenant, read(args.packet))
        print(json.dumps(value, indent=2))


if __name__ == "__main__":
    main()
