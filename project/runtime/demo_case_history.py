"""Run the two-workflow calibration replay and save the signed inputs and query results."""
import argparse
from contextlib import closing
import json
from pathlib import Path
import sqlite3
import subprocess
import sys

from securesystemslib.dsse import Envelope
from securesystemslib.exceptions import VerificationError
from securesystemslib.signer import CryptoSigner

from case_history import Ledger, MEDIA, POLICY
from records import digest, encode, require, write


def fingerprint(packet):
    return digest(encode(packet))


def exercise_reviews(out, ledger, sign, cli, rejects):
    def packet(notice, decision, outcome, reason, role="issuer", **overrides):
        _, n, _ = ledger.event("correction", "north", notice)
        _, d, _ = ledger.event("decision", "north", decision)
        body = dict(notice=notice, decision=decision, noticeHash=fingerprint(n), decisionHash=fingerprint(d),
                    outcome=outcome, reason=reason)
        return sign("north", role, "disposition", **(body | overrides))

    def submit(name, signed):
        path = out / f"north-review-{name}.json"
        write(path, signed)
        return cli("disposition", "north", path)

    def open_ids(response):
        return [r["decision"] for r in response["reviews"] if r["status"] == "open"]

    before = ledger.horizon()
    interval = cli("reviews", "north", "interval")
    withdrawal = cli("reviews", "north", "withdrawal")
    require(open_ids(interval) == ["machine-10", "batch-19"] and interval["openCount"] == 2, "interval queue")
    require(withdrawal["openCount"] == 4, "withdrawal queue")
    require(cli("reviews", "north", "withdrawal", "--as-of", before - 1)["status"] == "notRecorded",
            "future notice visible")
    require(cli("reviews", "south", "interval")["status"] == "notRecorded", "cross-tenant queue")

    args = ("interval", "machine-10", "upheld", "Fixture reviewer accepted a repeat measurement.")
    signed = packet(*args)
    for invalid, error in [(packet(*args, role="ci"), VerificationError),
                           (packet(*args, noticeHash="0" * 64), ValueError),
                           (packet(*args, decisionHash="0" * 64), ValueError),
                           (packet("interval", "machine-09", "upheld", "Outside the interval"), ValueError),
                           (packet("interval", "out-of-range", "setAside", "Already refused"), ValueError)]:
        rejects(lambda: ledger.record("disposition", "north", invalid), error, "invalid disposition accepted")
    rejects(lambda: ledger.record("disposition", "south", signed), VerificationError, "cross-tenant disposition")
    original = cli("explain", "north", "machine-10")["original"]
    receipt = submit("interval-machine-10", signed)
    require(ledger.record("disposition", "north", signed) == receipt and ledger.horizon() == before + 1,
            "disposition retry changed history")
    conflict = packet("interval", "machine-10", "setAside", "Conflicting final disposition")
    rejects(lambda: ledger.record("disposition", "north", conflict), ValueError, "conflicting disposition")
    remaining = cli("reviews", "north", "interval")
    require(open_ids(remaining) == ["batch-19"] and remaining["reviews"][0]["disposition"] == receipt
            and remaining["noticeHash"] == receipt["noticeHash"]
            and remaining["reviews"][0]["decisionHash"] == receipt["decisionHash"],
            "review receipt missing from interval queue")
    require(cli("reviews", "north", "interval", "--as-of", before) == interval, "historical queue changed")
    require(open_ids(cli("reviews", "north", "withdrawal")) == open_ids(withdrawal), "notice scopes mixed")
    second = submit("withdrawal-machine-10", packet("withdrawal", "machine-10", "setAside",
                                                   "Fixture reviewer set the release aside after withdrawal."))
    after = cli("reviews", "north", "withdrawal")
    require(after["openCount"] == 3 and open_ids(after) == ["batch-19", "machine-09", "batch-20"]
            and after["reviews"][0]["disposition"] == second, "withdrawal queue")
    require(cli("explain", "north", "machine-10")["original"] == original, "review rewrote acceptance")
    write(out / "review-queues.json", dict(interval=remaining, withdrawal=after))


def run(out):
    out.mkdir(parents=True, exist_ok=False)
    keys = {tenant: {role: CryptoSigner.generate_ed25519() for role in ("service", "issuer", "ci", "authority")}
            for tenant in ("north", "south")}
    roots = {tenant: {"keys": {role: dict(id=k.public_key.keyid, key=k.public_key.to_dict())
                               for role, k in roles.items()}} for tenant, roles in keys.items()}
    database, root_file = out / "history.sqlite", out / "roots.json"
    write(root_file, roots)

    def sign(tenant, role, kind, **body):
        env = Envelope(encode(dict(tenant=tenant, **body)), MEDIA.format(kind), {})
        env.sign(keys[tenant][role])
        return env.to_dict()

    def cli(*args):
        reply = subprocess.run([sys.executable, "-B", str(Path(__file__).with_name("case_history.py")),
                                str(database), str(root_file), *map(str, args)], check=True, capture_output=True)
        return json.loads(reply.stdout)

    def certificate(tenant, start=0):
        return sign(tenant, "authority", "certificate", instrument="gauge-7", start=start, stop=40)

    shared, replacement, southern = certificate("north"), certificate("north", 1), certificate("south")

    def decision(tenant, identifier, workflow, tick, cert, value, approval_stop=60):
        subject = identifier + "-subject"
        scope = dict(subject=subject, workflow=workflow)
        m = sign(tenant, "ci", "measurement", **scope, instrument="gauge-7", certificate=fingerprint(cert),
                 measuredAt=tick, value=value)
        a = sign(tenant, "issuer", "approval", **scope, policy=POLICY, measurement=fingerprint(m),
                 start=45, stop=approval_stop)
        r = sign(tenant, "service", "request", **scope, id=identifier, decidedAt=50, approval=fingerprint(a))
        return dict(request=r, approval=a, measurement=m, certificate=cert)

    rows = [
        ("north", "machine-10", "machineRelease", 10, shared, 4, True),
        ("north", "batch-19", "batchAcceptance", 19, shared, 8, True),
        ("north", "machine-09", "machineRelease", 9, shared, 3, True),
        ("north", "batch-20", "batchAcceptance", 20, shared, 12, True),
        ("north", "other-revision", "machineRelease", 15, replacement, 4, True),
        ("south", "machine-10", "machineRelease", 10, southern, 4, True),
        ("north", "out-of-range", "batchAcceptance", 15, shared, 13, False),
    ]
    originals = {}
    with closing(sqlite3.connect(database)) as db:
        ledger = Ledger(db, roots)

        def record(kind, tenant, name, packet):
            filename = out / f"{tenant}-{name}.json"
            write(filename, packet)
            return cli(kind, tenant, filename)

        for tenant, name, workflow, tick, cert, value, expected in rows:
            packet = decision(tenant, name, workflow, tick, cert, value)
            original = record("decision", tenant, name, packet)
            originals[tenant, name] = original
            require(original["accepted"] is expected, name)
            expected_path = [[dict(revision=fingerprint(packet[k]), tick=t) for k, t in
                              [("approval", 50), ("measurement", tick), ("certificate", tick)]]]
            require(original["receipt"]["paths"] == expected_path, "incomplete evidence path")
        require(not originals["north", "out-of-range"]["checks"]["measurementInRange"], "value control")

        def correction(name, since, stop, role="authority"):
            return sign("north", role, "correction", id=name, revision=fingerprint(shared), since=since,
                        stop=stop, reason="calibration record amended")

        def rejects(operation, error, message):
            before = ledger.horizon()
            try:
                operation()
            except error:
                require(ledger.horizon() == before, "failed operation changed ledger")
                return
            raise ValueError(message)

        first = correction("interval", 10, 20)
        rejects(lambda: ledger.record("correction", "north", correction("wrong-role", 10, 20, "ci")),
                VerificationError, "wrong role accepted")
        rejects(lambda: ledger.record("correction", "south", first), VerificationError, "wrong tenant accepted")
        rejects(lambda: ledger.record("correction", "north", correction("empty", 10, 10)),
                ValueError, "empty interval accepted")
        notice = record("correction", "north", "interval", first)
        first_seq = notice["sequence"]
        require(ledger.record("correction", "north", first) == notice, "notice replay")
        rejects(lambda: ledger.record("correction", "north", correction("interval", 9, 20)),
                ValueError, "conflicting ID accepted")

        def check_impact(name, expected_ids):
            seq, _, notice = ledger.event("correction", "north", name)
            c = notice["correction"]
            # Independent full scan uses ordinary Python, never the SQL index or Lean query.
            expected = []
            for raw, in db.execute("SELECT result FROM events WHERE kind='decision' ORDER BY seq"):
                result = json.loads(raw)
                r = result["receipt"]
                if not result["accepted"] or r["sequence"] >= seq or r["tenant"] != c["tenant"]:
                    continue
                paths = [p for p in r["paths"] if any(u["revision"] == c["revision"] and u["tick"] >= c["since"]
                         and (c["stop"] is None or u["tick"] < c["stop"]) for u in p)]
                if paths:
                    expected.append(dict(id=r["id"], tenant=r["tenant"], paths=paths))
            actual = cli("impact", "north", name)
            require(actual == expected and [r["id"] for r in actual] == expected_ids, "wrong impact set or path")
            return actual

        interval = check_impact("interval", ["machine-10", "batch-19"])
        current = {}
        for tenant, name, _, _, _, _, accepted in rows:
            original = originals[tenant, name]
            seq = original["receipt"]["sequence"]
            before = cli("explain", tenant, name, "--as-of", seq)
            after = cli("explain", tenant, name, "--as-of", first_seq)
            impacted = tenant == "north" and name in ("machine-10", "batch-19")
            expected_status = ("needsReview" if impacted else "supported") if accepted else "refused"
            require(before["status"] == ("supported" if accepted else "refused") and not before["corrections"],
                    "incorrect original explanation")
            require(after["status"] == expected_status and after["original"] == before["original"] == original,
                    "historical decision changed")
            require(after["evidence"] == before["evidence"] and len(before["signers"]) == 4, "lost original inputs")
            require([c["id"] for c in after["corrections"]] == (["interval"] if tenant == "north" and
                    (impacted or name == "out-of-range") else []), "wrong correction history")
            current[tenant + "/" + name] = dict(original=before["status"], afterInterval=after["status"])
        require(cli("explain", "north", "machine-10", "--as-of", 0)["status"] == "notRecorded", "future disclosure")
        require(cli("decision", "north", out / "north-machine-10.json") == originals["north", "machine-10"],
                "idempotent decision changed")
        require(ledger.horizon() == first_seq, "retries appended history")
        late = decision("north", "after-notice", "machineRelease", 10, shared, 4)
        refusal = record("decision", "north", "after-notice", late)
        require(not refusal["accepted"] and not refusal["checks"]["noKnownCorrection"], "known correction ignored")
        expired = record("decision", "north", "expired", decision("north", "expired", "machineRelease", 5,
                                                                  shared, 4, approval_stop=50))
        require(not expired["accepted"] and not expired["checks"]["approvedAtDecision"], "expired approval accepted")
        mismatched = decision("north", "swapped", "machineRelease", 10, shared, 4)
        mismatched["certificate"] = replacement
        refused = record("decision", "north", "swapped", mismatched)
        require(not refused["accepted"] and not refused["checks"]["measurementBindsCalibration"], "substitution accepted")

        full = record("correction", "north", "withdrawal", correction("withdrawal", 0, None))
        withdrawal = check_impact("withdrawal", ["machine-10", "batch-19", "machine-09", "batch-20"])
        require(check_impact("interval", ["machine-10", "batch-19"]) == interval, "retroactive impact changed")
        for tenant, name, _, _, _, _, accepted in rows:
            now = cli("explain", tenant, name)
            changed = tenant == "north" and name in [r["id"] for r in withdrawal]
            expected = ("needsReview" if changed else "supported") if accepted else "refused"
            require(now["status"] == expected, "incorrect withdrawal outcome")
            current[tenant + "/" + name]["afterWithdrawal"] = now["status"]
        history = cli("explain", "north", "machine-10", "--as-of", first_seq)
        require([c["id"] for c in history["corrections"]] == ["interval"], "later knowledge leaked")
        write(out / "historical-explanation.json", history)
        exercise_reviews(out, ledger, sign, cli, rejects)
        summary = dict(policy=POLICY, intervalSequence=first_seq, withdrawalSequence=full["sequence"],
                       intervalAffected=[r["id"] for r in interval], withdrawalAffected=[r["id"] for r in withdrawal],
                       decisions=current, afterNotice=refusal["accepted"], indexedMatchesFullScan=True)
        write(out / "summary.json", summary)
        print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    run(parser.parse_args().output)
