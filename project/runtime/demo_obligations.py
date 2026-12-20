"""Derive obligations from the original two policies. No decision-to-remedy table is used."""
import argparse
from dataclasses import replace
import json
from pathlib import Path

from demo_automatic_revalidation import baseline, CLOCK, connect, DemoClock, PROFILES
from demo_revalidation import profile, sign
from minimum_evidence import _ordered, _problem, search
from records import digest, encode, read, require, write
from resolution import ReviewDesk
from revalidation import Ledger, decode_pin
from review_signing import approve, credentials


def observations(policy, values):
    """Synthetic inventory of possible reinspections, one per stream, unrelated to which rule failed."""
    newest = {}
    for pin in policy.slots.values():
        stream = pin.predicate, pin.source
        if stream not in newest or newest[stream].revision < pin.revision:
            newest[stream] = pin
    available = {}
    for pin in newest.values():
        text = "Fresh inspection of " + values[pin]
        available[replace(pin, revision=pin.revision + 1, artifact=digest(text.encode()))] = text
    return available


class Example:
    def __init__(self, db, name, public, readonly=False, catalog=True):
        policy, values, fixed, primary, _, _, contrary, decision, middle = profile(name)
        self.name = name
        self.clock = DemoClock(12)
        self.primary, self.secondary, self.contrary = primary, fixed[1], contrary
        self.middle, self.decision = middle + "@1", decision + "@1"
        self.available = observations(policy, values) if catalog else {}
        self.ledger = Ledger(db, policy, public["roots"], clock=self.clock, clock_id=CLOCK, readonly=readonly)
        self.desk = ReviewDesk.from_graph(self.ledger, public["reviewer"], self.available, readonly=readonly)

    def start(self, keys):
        baseline(self.ledger, keys, self.name)
        self.ledger.append(sign(keys, "challenge", "first-audit", self.primary, 11, expiry=15,
                                reason=self.contrary))

    def second(self, keys):
        self.clock.tick = 13
        self.ledger.append(sign(keys, "challenge", "independent-audit", self.secondary, 13, expiry=16,
                                reason="Second audit disputes the " + self.secondary.predicate + " record"))

    def supply(self, keys, wire, expiry=45):
        pin = decode_pin(wire, self.ledger.policy.scope)
        role = "observe" if pin.source in self.ledger.policy.observers else "support"
        self.ledger.append(sign(keys, role, "check-" + pin.predicate + "-" + pin.source, pin,
                                self.clock.tick, expiry=expiry, observation=self.available[pin]))


def exercise(ex, keys):
    ex.start(keys)
    require(ex.desk.minimum_evidence()["joint"]["status"] == "infeasible", "challenge bypassed")
    ex.second(keys)
    ex.clock.tick = 15
    require(not any(r["eligible"] for r in ex.desk.queue().values()), "premature eligibility")
    ex.clock.tick = 16
    plan = ex.desk.minimum_evidence()["joint"]
    require(plan["minimum"] == 2, "expected two shared observations")
    for wire in plan["plans"][0]:
        ex.supply(keys, wire)
    require(ex.desk.minimum_evidence()["joint"]["minimum"] == 0, "plan insufficient")
    for rule in plan["order"]:
        item = ex.desk.queue()[rule]
        require(item["eligible"], "dependency order differs")
        ex.desk.resolve(approve(keys, item, "Simulated review of derived evidence"))
    require(not ex.desk.queue(), "pending review")
    ex.clock.tick = 20
    require(ex.desk.minimum_evidence()["joint"]["status"] == "infeasible", "expired pin was rebound")


def assess(ex):
    batches = ex.ledger.monitor.audit()
    audit = ex.desk.audit()
    events = ex.ledger._events()
    cases, stages = {}, []
    require(len(audit["receipts"]) == 4 and set(audit["open"]) == {ex.middle, ex.decision},
            "wrong resolution or expiry set")
    for batch in batches:
        if batch["tick"] > 16 or batch["mode"] == "arrival" and batch["tick"] == 16:
            break
        ex.desk._step(batch, events, cases)
        if not batch["number"]:
            continue
        snapshot = ex.desk.derivation.snapshot(batch, events)
        rows = ex.desk.derivation.infer(batch, events)
        queue = ex.desk._assess(batch, events, cases, sorted(cases))
        stages.append(dict(tick=batch["tick"], snapshot=snapshot, derived={n: r["duties"] for n, r in rows.items()},
                           pending={n: item["obligations"] for n, item in queue.items()}))
    require([s["tick"] for s in stages] == [12, 13, 15, 16], "missing watch boundary")
    one, both, partial, clear = stages
    expected = {ex.middle, ex.decision, "alternative@1"}
    require(set(one["pending"]) == expected and set(both["pending"]) == expected | {"context@1"},
            "incorrect dependency traversal")
    require(all("archive@1" not in s["pending"] for s in stages), "mentions propagated")
    require(both["pending"] == partial["pending"] == clear["pending"], "recovery erased a review")
    require(all(not clear["derived"][n] for n in clear["pending"]), "original policy still blocked")
    require(all(len(clear["pending"][n]) == 2 for n in expected), "second failure lost")
    order = _ordered(ex.desk, cases, sorted(cases))
    plan, = search([_problem(ex.desk, events[:clear["snapshot"]["cutoff"]], cases, order, 16)], 4096)
    require(plan["minimum"] == 2 and len(plan["plans"]) == 1, "ambiguous joint minimum")
    submitted = [e["pin"] for e in events[clear["snapshot"]["cutoff"]:]]
    require(plan["plans"][0] == submitted, "different evidence was supplied")
    require([r["review"]["proposal"]["rule"] for r in audit["receipts"]] == order, "review order differs")
    for name in expected:
        require(ex.ledger.replay(name)["tick"] == 12, "original receipt changed")
    return dict(stages=stages, joint=plan, expiry=sorted(audit["open"]), subject=ex.ledger.policy.scope.subject,
                receipts=audit["receipts"], config=audit["config"])


def render(report):
    lines = ["# Evidence obligations derived from requirements", "",
             "These two synthetic replays start with the original graph and signed records. "
             "A first challenge arrives at tick 12 and a second at tick 13. "
             "The table shows the outstanding reviews after both challenges.", ""]
    for name, title in PROFILES.items():
        result = report["profiles"][name]
        first, second = result["stages"][:2]
        lines += [f"## {title}", "", f"Subject `{result['subject']}`", "",
                  "| Reopened decision | Required path to the evidence | Fresh observation | Added at tick |",
                  "| --- | --- | --- | ---: |"]
        for rule in result["joint"]["order"]:
            for d in second["pending"][rule]:
                group = d["path"]["group"]
                label = group[0]["predicate"] + " from " + " or ".join(p["source"] for p in group)
                route = " → ".join(d["path"]["route"])
                tick = 12 if d in first["pending"].get(rule, []) else 13
                lines.append(f"| {rule} | {route} | {label} | {tick} |")
        selected = ", ".join(p["predicate"] + " from " + p["source"] for p in result["joint"]["plans"][0])
        lines += ["", f"**Smallest shared set at tick 16** — {selected}.",
                  "The observer covers both the direct and alternative requirements. "
                  "The backup alone would leave the direct requirement unmet.", "",
                  "The challenges ended at ticks 15 and 16. All four reviews stayed open until new evidence "
                  "and simulated reviewer signatures arrived. The archive only mentions the affected rule.", "",
                  "At tick 20 the original observation expired. " + " and ".join(result["expiry"]) +
                  " reopened. The policy pins the original revision. A fresh inspection alone cannot renew it.", ""]
    lines += ["[Lean derivations](ObligationReplay.lean) · [Full paths, facts and receipts](report.json)", "",
              "The inference rule asks for a fresh observation of every failed evidence group. The graph cannot "
              "supply domain requirements it does not express. No scientific or legal conclusion follows.", ""]
    return "\n".join(lines)


def validate(directory, verify):
    from obligation_proofs import lean_source
    path = directory / "evidence.sqlite"
    if not verify:
        directory.mkdir(parents=True)
        keys, public = credentials()
        write(directory / "trust.json", public)
        with connect(path) as db:
            for name in PROFILES:
                exercise(Example(db, name, public), keys)
    with connect(path, readonly=True) as db:
        public = read(directory / "trust.json")
        report = dict(synthetic=True, profiles={n: assess(Example(db, n, public, readonly=True)) for n in PROFILES})
    for filename, body in [("report.json", json.dumps(report, indent=2) + "\n"),
                           ("report.md", render(report)), ("ObligationReplay.lean", lean_source(report))]:
        target = directory / filename
        if verify:
            require(target.read_text(encoding="utf-8") == body, f"{filename} differs")
        else:
            target.write_text(body, encoding="utf-8")
    print("Both profiles passed. Four signed resolutions and two later reopenings per profile.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    validate(args.directory, args.verify)
