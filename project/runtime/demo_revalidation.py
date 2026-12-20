"""Replay synthetic evidence for two profiles, including corrections received after a review."""
import argparse
from contextlib import closing
from dataclasses import asdict
import json
from pathlib import Path
import sqlite3

from securesystemslib.dsse import Envelope
from securesystemslib.signer import CryptoSigner

from records import digest, encode, read, require, write
from revalidation import GATE, Ledger, MEDIA, Pin, Policy, ROLES, Rule, Scope


def profile(name):
    # Only the subject, predicates and claimed observations vary between adapters.
    if name == "research":
        subject = "study-17/patient-cohort@1"
        base = [("population", "protocol", "Patient cohort P, visit 1"),
                ("method", "analysis", "Specified arithmetic procedure v1")]
        key, observation = "patient-result", "Independent measurement for cohort P"
        contrary = "Review found the measurement was taken on the pooled cohort"
        intermediate, decision = "scoped-analysis", "conditional-statement-review"
    elif name == "prior-use":
        subject = "entity-X/US-site-1/build-42/operation-8"
        base = [("deployment", "manifest", "Build 42 deployed at site 1"),
                ("enabled", "configuration", "Feature enabled for operation 8"),
                ("purpose", "transaction", "Internal commercial workflow recorded for entity X")]
        key, observation = "execution", "Independent observation of operation 8 on build 42"
        contrary = "Configuration audit reports the feature was disabled for operation 8"
        intermediate, decision = "historical-practice", "counsel-packet-review"
    else:
        raise ValueError("unknown profile")
    scope = Scope("synthetic", name, subject)
    values = {}

    def pin(predicate, source, text, rev=1):
        p = Pin(scope, predicate, source, rev, digest(text.encode()))
        values[p] = text
        return p

    fixed = [pin(*row) for row in base]
    primary = pin(key, "observer", observation)
    alternate = pin(key, "backup", observation + " from alternate record")
    replacement = pin(key, "observer", observation + " after reinspection", 2)
    nodes = [Rule("context@1", tuple((p,) for p in fixed), mentions=(decision + "@1",)),
             Rule("archive@1", ((fixed[0],),), mentions=(intermediate + "@1",)),
             Rule("alternative@1", ((primary, alternate),), requires=("context@1",))]
    for rev, evidence in [(1, primary), (2, replacement)]:
        nodes.extend([Rule(f"{intermediate}@{rev}", ((evidence,),), requires=("context@1",)),
                      Rule(f"{decision}@{rev}", requires=(f"{intermediate}@{rev}",))])
    policy = Policy(scope, nodes, observers=("observer", "backup"))
    return policy, values, fixed, primary, alternate, replacement, contrary, decision, intermediate


def sign(keys, action, token, pin, start, *, role=None, **extra):
    body = dict(id=token, pin=pin.wire(), start=start, **extra)
    packet = Envelope(encode(body), MEDIA.format(action), {})
    packet.sign(keys[role or ROLES[action]])
    return packet.to_dict()


def record_fixture(ledger, keys, fixture):
    policy, values, fixed, primary, alternate, replacement, contrary, decision, _ = fixture

    def support(pin, token, start=0, expiry=50):
        action = "observe" if pin.source in policy.observers else "support"
        return sign(keys, action, token, pin, start, expiry=expiry, observation=values[pin])

    for i, p in enumerate(fixed):
        ledger.append(support(p, f"base-{i}"))
    ledger.append(support(alternate, "backup"))
    packet = support(primary, "primary", 10, 20)
    seq = ledger.append(packet)
    require(ledger.append(packet) == seq, "duplicate evidence changed history")
    ticket = ledger.inspect(decision + "@1", 11)
    receipt = ledger.commit("review", ticket, 12)
    ledger.append(sign(keys, "challenge", "adverse", primary, 11, expiry=15, reason=contrary))
    require(ledger.commit("review", ticket, 12) == receipt, "receipt retry changed history")
    ledger.append(support(replacement, "replacement", 18, 50))
    ledger.append(sign(keys, "retire", "supersession", primary, 18,
                       replacement=replacement.wire(), reason="Reinspection supersedes revision 1"))


def assess_fixture(ledger, fixture):
    policy, _, fixed, primary, _, successor, _, decision, intermediate = fixture
    old, new = decision + "@1", decision + "@2"
    first = len(fixed) + 2
    challenge, revised, retired = first + 1, first + 2, first + 3
    require(ledger.checkpoint()["sequence"] == retired, "unexpected event count")
    report = []

    def check(label, position, name, pin, expected, ready):
        seq, tick = position
        view = ledger.snapshot(tick, seq)[name]
        groups = [g for g in view["groups"] if g["alternatives"][0]["pin"] == pin.wire()]
        group, = groups
        item = group["alternatives"][0]
        require(item["state"] == expected and view["ready"] is ready, f"{label}: {view}")
        report.append(dict(case=label, rule=name, cutoff=seq, tick=tick, status=expected, ready=ready,
                           path=group["path"], records=[e["id"] for e in item["records"]]))

    check("missing", (first - 1, 12), old, primary, "missing", False)
    check("future", (first, 9), old, primary, "future", False)
    check("effective-start", (first, 10), old, primary, "supported", True)
    check("as-recorded", (first, 12), old, primary, "supported", True)
    check("retrospective", (challenge, 12), old, primary, "conflicting", False)
    check("challenge-ended", (challenge, 15), old, primary, "supported", True)
    check("expiry", (challenge, 20), old, primary, "expired", False)
    check("alternative-survives", (challenge, 20), "alternative@1", primary, "expired", True)
    check("before-retirement", (retired, 17), old, primary, "supported", True)
    check("successor-alone", (revised, 18), old, primary, "supported", True)
    check("superseded", (retired, 18), old, primary, "superseded", False)
    check("explicit-rebind", (retired, 18), new, successor, "supported", True)

    def impact(before, after, expected):
        delta = ledger.changes(before, after)
        # Independent complete evaluation checks the reverse index, including surviving alternatives.
        a = ledger.snapshot(before[1], before[0])
        b = ledger.snapshot(after[1], after[0])
        require(all(a[n] == b[n] or n in delta["rechecked"] for n in a), "missed affected descendant")
        require(sorted(n for n in a if a[n]["ready"] and not b[n]["ready"]) == delta["reopened"],
                "reopened set disagrees with full scan")
        require(sorted(n for n in a if b[n]["ready"] and not a[n]["ready"]) == delta["restored"],
                "restored set disagrees with full scan")
        require(delta["rechecked"] == sorted(expected), "unexpected traversal or mention propagation")
        require(all(delta["current"][n] == b[n] for n in expected), "incorrect indexed result")
        return dict(before=list(before), after=list(after),
                    **{k: delta[k] for k in ("rechecked", "reopened", "restored")})

    descendants = [intermediate + "@1", old, "alternative@1"]
    changes = {
        "challenge": impact((first, 12), (challenge, 12), descendants),
        "challengeEnded": impact((challenge, 14), (challenge, 15), descendants),
        "expiry": impact((challenge, 19), (challenge, 20), descendants),
        "replacement": impact((challenge, 18), (revised, 18), [intermediate + "@2", new]),
        "retirement": impact((revised, 18), (retired, 18), descendants),
    }
    require(len(changes["challenge"]["reopened"]) == 3 and
            len(changes["challengeEnded"]["restored"]) == 3 and
            changes["expiry"]["reopened"] == changes["retirement"]["reopened"] ==
            sorted([intermediate + "@1", old]), "incorrect alternative semantics")
    original = ledger.replay("review")
    require(original["result"]["ready"] and original["sequence"] == first and
            not ledger.inspect(old, 12)["result"]["ready"], "history was rewritten")
    return dict(subject=asdict(policy.scope), policy=policy.sha256, checkpoint=ledger.checkpoint(),
                cases=report, impact=changes, original=original, retrospective=ledger.inspect(old, 12))


def review_notes(report):
    lines = ["# Evidence revalidation", "",
             "Synthetic local replay. Ready means the evidence meets the review policy. "
             "It establishes neither a scientific conclusion nor a legal defense.", ""]
    for name, profile_result in report["profiles"].items():
        original = profile_result["original"]
        hindsight = profile_result["retrospective"]
        challenge, = [e for g in hindsight["result"]["groups"] for a in g["alternatives"]
                      for e in a["records"] if e["kind"] == "challenge"]
        lines.extend(["## " + {"research": "Research", "prior-use": "Prior commercial use"}[name], "",
                      f"At tick {original['tick']}, `{original['rule']}` was ready with evidence through "
                      f"sequence {original['sequence']}. Reassessing the same tick with knowledge through "
                      f"sequence {hindsight['sequence']} reopens the decision.", "",
                      f"The challenge arrived at sequence {challenge['seq']}. {challenge['reason']}.", "",
                      "| Case | Rule | Sequence | Tick | Primary evidence | Ready for review |",
                      "| --- | --- | ---: | ---: | --- | --- |"])
        for c in profile_result["cases"]:
            lines.append(f"| {c['case']} | {c['rule']} | {c['cutoff']} | {c['tick']} | {c['status']} | "
                         f"{'yes' if c['ready'] else 'no'} |")
        lines.extend(["", "| Change | Rechecked | Reopened | Restored |", "| --- | ---: | --- | --- |"])
        for change, result in profile_result["impact"].items():
            lines.append(f"| {change} | {len(result['rechecked'])} | {', '.join(result['reopened']) or '—'} | "
                         f"{', '.join(result['restored']) or '—'} |")
        lines.extend(["", "The archive has only a reference to the affected decision. It stays unchanged. "
                      "The alternative path survives expiry and supersession but cannot override a live challenge.", ""])
    lines.append("See [full evidence and dependency paths](report.json). The journal has no external anchor.")
    return "\n".join(lines) + "\n"


def validate(directory, verify=False):
    if not verify:
        directory.mkdir(parents=True)
    database, rootfile = directory / "evidence.sqlite", directory / "roots.json"
    if verify:
        roots = read(rootfile)
    else:
        keys = {role: CryptoSigner.generate_ed25519() for role in ROLES.values()}
        roots = {"keys": {role: dict(id=k.public_key.keyid, key=k.public_key.to_dict()) for role, k in keys.items()}}
        write(rootfile, roots)
    report = dict(schema="assurance.revalidation/1", synthetic=True, externallyAnchored=False,
                  engine=digest(GATE.read_bytes()), profiles={})
    uri = database.resolve().as_uri() + ("?mode=ro" if verify else "?mode=rwc")
    with closing(sqlite3.connect(uri, uri=True)) as db:
        for name in ("research", "prior-use"):
            fixture = profile(name)
            ledger = Ledger(db, fixture[0], roots, readonly=verify)
            if not verify:
                record_fixture(ledger, keys, fixture)
            report["profiles"][name] = assess_fixture(ledger, fixture)
    path = directory / "report.json"
    notes = directory / "report.md"
    if verify:
        require(encode(report) == encode(read(path)), "report or checkpoint differs")
        require(notes.read_text(encoding="utf-8") == review_notes(report), "review summary differs")
    else:
        path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
        notes.write_text(review_notes(report), encoding="utf-8")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    proof = validate(args.directory, args.verify)
    for name, entry in proof["profiles"].items():
        print(name, len(entry["cases"]), "cases and", len(entry["impact"]), "impact checks passed")
