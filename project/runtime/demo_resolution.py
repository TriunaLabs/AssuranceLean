"""Resolve two synthetic watch histories and export the concrete Lean closure obligations."""
import argparse
from dataclasses import replace
import json
from pathlib import Path

from securesystemslib.dsse import Envelope
from securesystemslib.signer import CryptoSigner

from demo_automatic_revalidation import baseline, CLOCK, connect, DemoClock, PROFILES
from demo_revalidation import profile, sign
from records import digest, encode, read, require, write
from resolution import MEDIA, ReviewDesk
from revalidation import Ledger, Pin, Policy, ROLES

# These requirements are inputs supplied by the domain owner.
REMEDIES = {
    "research": [
        ("cohort-rerun", "Rerun on cohort P at visit 1 with the pooled rows excluded"),
        ("claim-trace", "Corrected statement linked to the cohort-specific result and protocol"),
        ("backup-check", "Independent check of the backup measurement against the cohort roster"),
    ],
    "prior-use": [
        ("execution-trace", "Execution trace linking operation 8 to build 42 and the enabled configuration"),
        ("transaction-link", "Dated transaction record linking operation 8 to entity X and site 1"),
        ("backup-check", "Independent reconciliation of the backup log with operation 8"),
    ],
}


def credentials():
    keys = {role: CryptoSigner.generate_ed25519() for role in [*ROLES.values(), "reviewer"]}
    public = {role: dict(id=k.public_key.keyid, key=k.public_key.to_dict()) for role, k in keys.items()}
    return keys, dict(reviewer=public.pop("reviewer"), roots={"keys": public})


class Example:
    def __init__(self, db, name, public, clock, readonly=False):
        group, values, _, primary, backup, replacement, reason, decision, middle = profile(name)
        self.name, self.clock, self.values = name, clock, values
        self.primary, self.reason = primary, reason
        self.rules = [middle + "@1", decision + "@1", "alternative@1"]
        # Pin renewal routes in advance. Only the backup route accepts the backup renewal.
        text = values[backup] + " after a second inspection"
        renewed = replace(backup, revision=2, artifact=digest(text.encode()))
        values[renewed] = text
        self.renewals = [replacement, renewed]
        rules = []
        for rule in group.rules.values():
            if rule.name == self.rules[0]:
                rule = replace(rule, groups=((primary, replacement),))
            elif rule.name == self.rules[2]:
                rule = replace(rule, groups=((primary, backup, renewed),))
            rules.append(rule)
        policy = Policy(group.scope, rules, observers=(*group.observers, "inspection"))
        self.ledger = Ledger(db, policy, public["roots"], clock=clock, clock_id=CLOCK, readonly=readonly)
        self.extra = {}
        for rule, (predicate, description) in zip(self.rules, REMEDIES[name], strict=True):
            pins = []
            for revision in (1, 2):
                text = f"{description} (inspection {revision})"
                pin = Pin(group.scope, predicate, "inspection", revision, digest(text.encode()))
                values[pin] = text
                pins.append(pin)
            self.extra[rule] = pins
        self.desk = ReviewDesk(self.ledger, {rule: [pins] for rule, pins in self.extra.items()},
                               public["reviewer"], readonly=readonly)

    def start(self, keys):
        baseline(self.ledger, keys, self.name)
        self.ledger.append(sign(keys, "challenge", "audit", self.primary, 11, expiry=15, reason=self.reason))

    def observe(self, keys, pin, expiry=45):
        token = f"{pin.predicate}-{pin.source}-{pin.revision}"
        self.ledger.append(sign(keys, "observe", token, pin, self.clock.tick,
                                expiry=expiry, observation=self.values[pin]))


def approve(keys, review, reason="Reviewed the attached evidence and dependency paths"):
    packet = Envelope(encode(dict(proposal=review["proposal"], reason=reason)), MEDIA, {})
    packet.sign(keys["reviewer"])
    return packet.to_dict()


def exercise(ex, keys):
    ex.start(keys)
    middle, decision, alternate = ex.rules
    review = ex.desk.queue()
    require(set(review) == set(ex.rules) and all(not v["eligible"] for v in review.values()), "initial queue")
    for rule in ex.rules:
        ex.observe(keys, ex.extra[rule][0])
    blocked = ex.desk.queue()
    require(all(not v["eligible"] and v["followUp"][0]["met"] for v in blocked.values()), "challenge bypass")
    ex.clock.tick = 15

    def resolve(rule):
        item = ex.desk.queue()[rule]
        require(item["eligible"] and not item["closed"], "expected a review awaiting a signature")
        packet = approve(keys, item)
        receipt = ex.desk.resolve(packet)
        require(receipt == ex.desk.resolve(packet), "resolution retry changed history")

    queue = ex.desk.queue()
    require(queue[decision]["pending"] == [middle] and not queue[decision]["eligible"], "missing dependency")
    resolve(middle)
    resolve(decision)
    resolve(alternate)
    require(not ex.desk.queue(), "first round still open")
    for tick, renewal, affected in [(20, ex.renewals[0], [middle, decision]), (30, ex.renewals[1], [alternate])]:
        ex.clock.tick = tick
        queue = ex.desk.queue()
        require(set(queue) == set(affected), "wrong decisions reopened")
        ex.observe(keys, renewal)
        queue = ex.desk.queue()
        require(all(not q["eligible"] and q["followUp"][0]["alternatives"][0]["state"] == "predates-review"
                    for q in queue.values()), "previous inspection was reused")
        for rule in affected:
            ex.observe(keys, ex.extra[rule][1])
            resolve(rule)
        require(not ex.desk.queue(), "renewal unresolved")


def assess(ex):
    result = ex.desk.audit()
    receipts = result["receipts"]
    require(not result["open"] and len(receipts) == 6, "incomplete resolution history")
    for receipt, rule, tick in zip(receipts, ex.rules * 2, [15, 15, 15, 20, 20, 30], strict=True):
        item = receipt["review"]
        require(item["proposal"]["rule"] == rule and item["closed"] and receipt["tick"] == tick,
                "wrong resolution")
    originals = [ex.ledger.replay(rule) for rule in ex.rules]
    require(all(r["tick"] == 12 and r["result"]["ready"] for r in originals), "original review lost")
    return dict(**result, subject=ex.ledger.policy.scope.subject, challenge=ex.reason,
                originalReceipts=[dict(rule=r["rule"], sequence=r["sequence"], head=r["head"]) for r in originals])


def render(report):
    lines = ["# Resolving reopened decisions", "",
             "Two synthetic cases use signed records and a separate reviewer key. For each closure, "
             "[the Lean replay](ResolutionReplay.lean) also removes the indicated inspection record. "
             "The original evidence still passes, but closure fails. Times are simulation ticks.", ""]
    for name, title in PROFILES.items():
        record = report["profiles"][name]
        lines += [f"## {title}", "", record["challenge"] + ".", "",
                  "All three decisions reopened at tick 12. The extra records arrived during the challenge. "
                  "The gate withheld closure until the challenge ended at tick 15 and each review was signed.", "",
                  "| Decision | Additional evidence required | Prerequisite | First close (tick / record) | Closed again (tick / record) |",
                  "| --- | --- | --- | --- | --- |"]
        for i, (_, description) in enumerate(REMEDIES[name]):
            first, second = [record["receipts"][j] for j in (i, i + 3)]
            view = first["review"]
            parent = ", ".join(view["prerequisites"]) or "None"
            rule = view["proposal"]["rule"]
            dates = [f"{r['tick']} / #{inspection(r)}" for r in (first, second)]
            lines.append(f"| {rule} | {description} | {parent} | {dates[0]} | {dates[1]} |")
        lines += ["", "At tick 20 the primary observation expired. A new primary observation restored "
                  "the original evidence for the first two decisions. Each still needed a fresh inspection. "
                  "At tick 30 the backup expired. Only the alternative needed a renewed backup and a fresh check.", "",
                  "All six closures replayed. All three original receipts remain intact. No review is pending at tick 30.", ""]
    lines += ["[Signed review references, evidence pins and gate inputs](report.json)", "",
              "These examples use illustrative review requirements. Lean checks them against the modeled records. "
              "The host verifies signatures, scope and chronology. This replay establishes no scientific or legal conclusion.", ""]
    return "\n".join(lines)


def inspection(receipt):
    q = receipt["review"]["witness"]
    seq, = [f["seq"] for f in q["facts"] if f["kind"] == "support" and f["seq"] > q["opened"]
            and f["pin"] in q["remedy"][0]]
    return seq


def lean_source(report):
    lines = ["import AssuranceLean.Resolution", "", "set_option warningAsError true",
             "open Assurance.Revalidation Assurance.Revalidation.Resolution", "namespace ResolutionReplay", "",
             "def omitRecord (q : Request) (seq : Nat) : Request :=",
             "  { q with facts := q.facts.filter fun f => f.seq != seq }", ""]
    lookup = {}

    def ref(pin):
        key = encode(pin)
        if key not in lookup:
            name = f"p{len(lookup)}"
            fields = ["workspace", "profile", "subject", "predicate", "source", "revision", "artifact"]
            values = ", ".join(json.dumps(pin[k]) for k in fields)
            lines.append(f"def {name} : Pin := ⟨{values}⟩")
            lookup[key] = name
        return lookup[key]

    def groups(rows):
        return "[" + ", ".join("[" + ", ".join(ref(p) for p in row) + "]" for row in rows) + "]"

    for name, entry in report["profiles"].items():
        for i, receipt in enumerate(entry["receipts"], 1):
            q = receipt["review"]["witness"]
            require(q["approved"] and not q["pending"], "invalid approval witness")
            tag = name.replace("-", "_") + str(i)
            facts = [f"⟨{ref(f['pin'])}, {f['seq']}, .{f['kind']}, {f['start']}, {f['expiry']}⟩" for f in q["facts"]]
            base, remedy = groups(q["original"]), groups(q["remedy"])
            lines += ["", f"-- {receipt['review']['proposal']['rule']} at tick {receipt['tick']}",
                      f"def {tag} : Request := ⟨{q['opened']}, {q['cutoff']}, {q['atTime']},",
                      "  [" + ",\n   ".join(facts) + "],", f"  {base}, {remedy}, [], true⟩",
                      f"theorem {tag}_closed : close {tag} = true := by decide",
                      f"theorem {tag}_needs_inspection :",
                      f"    ready (baseRows (omitRecord {tag} {inspection(receipt)})) = true ∧",
                      f"    close (omitRecord {tag} {inspection(receipt)}) = false := by decide", ""]
    return "\n".join(lines + ["end ResolutionReplay", ""])


def validate(directory, verify):
    roots = directory / "trust.json"
    if verify:
        public = read(roots)
    else:
        directory.mkdir(parents=True)
        keys, public = credentials()
        write(roots, public)
    path = directory / "evidence.sqlite"
    if not verify:
        with connect(path) as db:
            for name in PROFILES:
                exercise(Example(db, name, public, DemoClock(12)), keys)
    with connect(path, readonly=True) as db:
        report = dict(schema="assurance.resolution/1", synthetic=True, externallyAnchored=False, profiles={
            n: assess(Example(db, n, public, DemoClock(30), readonly=True)) for n in PROFILES})
    for filename, body in [("report.json", json.dumps(report, indent=2) + "\n"),
                           ("report.md", render(report)), ("ResolutionReplay.lean", lean_source(report))]:
        output = directory / filename
        if verify:
            require(output.read_text(encoding="utf-8") == body, f"{filename} differs from replay")
        else:
            output.write_text(body, encoding="utf-8")
    for name in PROFILES:
        print(name, "6 signed closures, 3 original receipts, 0 pending at tick 30")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    validate(args.directory, args.verify)
