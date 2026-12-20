"""Run discovery before revealing any proposed additions, then replay the selected signed records."""
import argparse
from contextlib import closing
import json
from pathlib import Path
import sqlite3

from demo_automatic_revalidation import DemoClock, PROFILES
from demo_resolution import Example, approve, credentials
from demo_revalidation import sign
from minimum_evidence import GATE
from records import digest, encode, read, require, write
from revalidation import decode_pin

STAGES = [(12, "Active challenge"), (15, "Challenge ended"), (20, "Primary expired"), (30, "Backup expired")]


def identity(pin):
    return f"{pin['predicate']}/{pin['source']}@{pin['revision']}"


def example(db, name, public, keys, journal):
    clock = DemoClock(12)
    ex = Example(db, name, public, clock)
    ledger, desk = ex.ledger, ex.desk
    if keys:
        ex.start(keys)
        journal["seed"] = [json.loads(row[0]) for row in db.execute(
            "SELECT packet FROM evidence_event WHERE scope=? ORDER BY seq", (ledger.scope,))]
    else:
        for packet in journal["seed"][:-1]:
            ledger.append(packet)
        for rule in ex.rules:
            ledger.commit(rule, ledger.inspect(rule, 12), 12)
        ledger.monitor.enable()
        ledger.append(journal["seed"][-1])

    stages = []
    for tick, title in STAGES:
        clock.tick = tick
        before = ledger.checkpoint()
        result = desk.minimum_evidence()
        require(before == ledger.checkpoint(), "planning changed signed evidence")
        joint = result["joint"]
        require(joint and joint["plans"] is not None, "missing or incomplete search")
        entry = dict(title=title, result=result)
        stages.append(entry)
        if tick == 12:
            require(all(x["status"] == "infeasible" for x in [*result["decisions"].values(), joint]),
                    "challenge could be bypassed")
            continue

        # Deterministic demonstration choice among ties. Only now do we consult the fixture observations.
        chosen = min(joint["plans"], key=lambda ps: sorted(map(identity, ps)))
        entry["chosen"] = chosen
        packets = journal.setdefault(str(tick), [])
        for i, wire in enumerate(chosen):
            pin = decode_pin(wire, ledger.policy.scope)
            if keys:
                action = "observe" if pin.source in ledger.policy.observers else "support"
                packets.append(sign(keys, action, identity(wire), pin, tick, expiry=45, observation=ex.values[pin]))
            ledger.append(packets[i])
            require(ledger._events()[-1]["pin"] == wire, "submitted record differs from recommendation")
        ready = desk.minimum_evidence()
        require(ready["joint"]["plans"] == [[]] and set(ready["decisions"]) == set(result["decisions"]),
                "chosen plan did not satisfy the reopened cases")
        entry["after"] = ready["joint"]
        for j, rule in enumerate(joint["order"], len(chosen)):
            item = desk.queue()[rule]
            require(item["eligible"] and not item["closed"], "review order or approval error")
            if keys:
                packets.append(approve(keys, item, "Simulated sign-off after evidence planning"))
            receipt = desk.resolve(packets[j])
            require(receipt["review"]["proposal"] == item["proposal"], "different proposal resolved")
        require(len(packets) == len(chosen) + len(joint["order"]) and not desk.queue(), "unexpected pending review")
    audit = desk.audit()
    require(not audit["open"] and len(audit["receipts"]) == 6, "unexpected receipt count")
    for rule in ex.rules:
        require(ledger.replay(rule)["tick"] == 12, "original receipt changed")
    return dict(stages=stages, closures=[r["packet"] for r in audit["receipts"]])


def plans(entry):
    yield from entry["result"]["decisions"].items()
    yield "Together", entry["result"]["joint"]
    if "after" in entry:
        yield "After submission", entry["after"]


def lean_source(report):
    lines = ["import AssuranceLean.MinimumEvidence", "", "set_option warningAsError true",
             "set_option maxHeartbeats 4000000", "open Assurance.Revalidation Assurance.Revalidation.MinimumEvidence",
             "namespace MinimumReplay", ""]
    refs = {}

    def ref(pin):
        key = encode(pin)
        if key not in refs:
            name = f"p{len(refs)}"
            fields = ["workspace", "profile", "subject", "predicate", "source", "revision", "artifact"]
            values = ", ".join(json.dumps(pin[k]) for k in fields)
            lines.append(f"def {name} : Pin := ⟨{values}⟩")
            refs[key] = name
        return refs[key]

    def array(items):
        return "[" + ", ".join(items) + "]"

    def groups(rows):
        return array(array(map(ref, row)) for row in rows)

    for name, profile in report["profiles"].items():
        for stage in profile["stages"]:
            for i, (rule, result) in enumerate(plans(stage)):
                p = result["problem"]
                tag = name.replace("-", "_") + f"_{p['atTime']}_{i}"
                facts = array(f"⟨{ref(f['pin'])}, {f['seq']}, .{f['kind']}, {f['start']}, {f['expiry']}⟩"
                              for f in p["facts"])
                goals = array(f"⟨{json.dumps(g['name'])}, {json.dumps(g['needs'])}, {g['opened']}, "
                              f"{groups(g['original'])}, {groups(g['remedy'])}⟩" for g in p["goals"])
                answers = groups(result["plans"])
                lines += ["", f"-- {rule} at tick {p['atTime']}", f"def {tag} : Problem :=",
                          f"  ⟨{p['cutoff']}, {p['atTime']}, {facts}, {goals}⟩",
                          f"theorem {tag}_exact : solve {tag} = {answers} := by decide +kernel"]
    return "\n".join(lines + ["", "end MinimumReplay", ""])


def render(report):
    lines = ["# Minimum evidence for reopened reviews", "",
             "The search counts distinct new records, including evidence for any unresolved prerequisite. "
             "It assumes permitted records can be obtained and authenticated at the indicated tick. "
             "Each review still needs its own signature.", ""]
    for name, title in PROFILES.items():
        lines += [f"## {title}", "", "| Tick | Decision | Minimum | Ties | One minimum plan |",
                  "| ---: | --- | ---: | ---: | --- |"]
        for entry in report["profiles"][name]["stages"]:
            for rule, result in plans(entry):
                if rule == "After submission":
                    continue
                if not result["plans"]:
                    detail = "Active challenge blocks all additions"
                else:
                    choice = min(result["plans"], key=lambda ps: sorted(map(identity, ps)))
                    detail = ", ".join(f"`{identity(p)}`" for p in choice)
                count = "—" if result["minimum"] is None else result["minimum"]
                lines.append(f"| {entry['result']['tick']} | {rule} | {count} | {len(result['plans'])} | {detail} |")
        lines += ["", "At tick 15 either permitted inspection revision could supply each fresh observation. "
                  "The replay selected revision 1. At tick 20 the two reviews share one renewal. "
                  "At tick 30 only the alternative route needs more evidence.", ""]
    lines += ["Each submitted plan left zero additional evidence required before simulated approvals. "
              "All 12 signed closures replayed. Six earlier receipts remained intact.", "",
              "The policy defines acceptable sources and records. This finite search establishes no scientific "
              "or legal conclusion. The example uses synthetic observations.", "",
              "[All tied plans and frozen inputs](report.json) · [Lean replay](MinimumReplay.lean)", ""]
    return "\n".join(lines)


def validate(directory, verify):
    snapshot = directory / "signed-inputs.json"
    if verify:
        inputs = read(snapshot)
        keys = None
    else:
        directory.mkdir(parents=True)
        keys, public = credentials()
        inputs = dict(public=public, records={name: {} for name in PROFILES})
    with closing(sqlite3.connect(":memory:")) as db:
        report = dict(synthetic=True, engine=digest(GATE.read_bytes()), profiles={
            name: example(db, name, inputs["public"], keys, inputs["records"][name]) for name in PROFILES})
    if not verify:
        write(snapshot, inputs)
    for filename, body in [("report.json", json.dumps(report, indent=2) + "\n"),
                           ("report.md", render(report)), ("MinimumReplay.lean", lean_source(report))]:
        path = directory / filename
        if verify:
            require(path.read_text(encoding="utf-8") == body, f"{filename} differs from replay")
        else:
            path.write_text(body, encoding="utf-8")
    for name, profile in report["profiles"].items():
        print(name, [(s["result"]["tick"], s["result"]["joint"]["minimum"]) for s in profile["stages"]])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    validate(args.directory, args.verify)
