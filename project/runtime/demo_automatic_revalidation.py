"""Two local workers, a controlled clock, signed inputs and read-only full-scan replay."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import closing
import json
from pathlib import Path
import sqlite3
from threading import Event
import time

from securesystemslib.signer import CryptoSigner

from demo_revalidation import profile, sign
from records import encode, read, require, write
from revalidation import Ledger, ROLES

PROFILES = {"research": "Research", "prior-use": "Prior commercial use"}
CLOCK = "evidence-demo-ticks"


class DemoClock:
    def __init__(self, tick):
        self.tick = tick

    def __call__(self):
        return self.tick


def connect(path, readonly=False):
    return closing(sqlite3.connect(path.resolve().as_uri() + ("?mode=ro" if readonly else "?mode=rwc"),
                                   uri=True, timeout=30))


def open_ledger(db, name, roots, clock, readonly=False):
    return Ledger(db, profile(name)[0], roots, clock=clock, clock_id=CLOCK, readonly=readonly)


def baseline(ledger, keys, name):
    policy, values, fixed, primary, backup, _, _, decision, middle = profile(name)
    for i, pin in enumerate([*fixed, primary, backup]):
        action = "observe" if pin.source in policy.observers else "support"
        expiry = 20 if pin == primary else 30 if pin == backup else 50
        ledger.append(sign(keys, action, f"record-{i}", pin, 10, expiry=expiry, observation=values[pin]))
    for rule in [decision + "@1", middle + "@1", "alternative@1"]:
        ledger.commit(rule, ledger.inspect(rule, 12), 12)
    ledger.monitor.enable()


def worker(path, name, roots, clock, stop, started):
    with connect(path) as db:
        ledger = open_ledger(db, name, roots, clock)
        started.set()
        ledger.monitor.run(stop, poll_seconds=0.05)


def exercise(path, roots, keys):
    clock = DemoClock(12)
    stop = Event()
    with connect(path) as db, ThreadPoolExecutor(max_workers=len(PROFILES)) as pool:
        ledgers = {name: open_ledger(db, name, roots, clock) for name in PROFILES}
        for name, ledger in ledgers.items():
            baseline(ledger, keys, name)
        started = {name: Event() for name in PROFILES}
        jobs = [pool.submit(worker, path, name, roots, clock, stop, started[name]) for name in PROFILES]
        try:
            for event in started.values():
                require(event.wait(30), "worker did not start")
            for name, ledger in ledgers.items():
                _, _, _, primary, _, _, reason, _, _ = profile(name)
                packet = sign(keys, "challenge", "audit", primary, 11, expiry=15, reason=reason)
                ledger.append(packet)
                ledger.append(packet)
                require(ledger.monitor.latest()["number"] == 1, "duplicate arrival or delayed recheck")
                if name == "research":
                    require(ledgers["prior-use"].monitor.latest()["number"] == 0, "scope leaked")
            # The producer changes only the clock. Readers never drive deadline processing.
            for tick in (15, 20, 30):
                clock.tick = tick
                timeout = time.monotonic() + 30
                while any(ledger.monitor.latest()["tick"] != tick for ledger in ledgers.values()):
                    for job in jobs:
                        if job.done():
                            job.result()
                    require(time.monotonic() < timeout, f"missed automatic deadline at {tick}")
                    stop.wait(0.02)
        finally:
            stop.set()
            for job in jobs:
                job.result()


def assess(ledger, name):
    _, _, _, _, _, _, _, decision, middle = profile(name)
    pair = sorted([middle + "@1", decision + "@1"])
    alternate = ["alternative@1"]
    all_three = sorted(pair + alternate)
    batches = ledger.monitor.audit()
    expected = [
        (12, "arrival", all_three, all_three, [], all_three),
        (15, "deadline", all_three, [], all_three, []),
        (20, "deadline", all_three, pair, [], pair),
        (30, "deadline", alternate, alternate, [], all_three),
    ]
    require(len(batches) == 5 and batches[0]["tick"] == 12, "unexpected batch count")
    for batch, row in zip(batches[1:], expected, strict=True):
        actual = tuple(batch[k] for k in ("tick", "mode", "rechecked", "reopened", "becameReady", "open"))
        require(actual == row, f"unexpected transition {actual}")
        require(batch["ready"]["archive@1"] and batch["ready"]["context@1"], "unrelated rule changed")
        require(batch["sequence"] == batches[0]["sequence"] + 1, "timer wrote evidence")
    originals = [ledger.replay(rule) for rule in all_three]
    require(all(r["sequence"] == batches[0]["sequence"] and r["tick"] == 12 for r in originals),
            "original receipts changed")
    return dict(policy=ledger.policy.sha256, subject=ledger.policy.scope.subject,
                receipts=[r["rule"] for r in originals], batches=batches)


def render(report):
    lines = ["# Automatic revalidation", "",
             "Two local workers followed signed, synthetic evidence. The clock advanced in test ticks. "
             "Each scope received one challenge after its three reviews. Only the clock changed after that.", ""]
    for name, title in PROFILES.items():
        result = report["profiles"][name]
        base, challenge, restored, expiry, backup = result["batches"]
        lines += [f"## {title}", "", f"Subject `{result['subject']}`", "",
                  challenge["causes"][0]["reason"] + ".", "",
                  "| Tick | Trigger | Rechecked | Reopened | Ready again |",
                  "| ---: | --- | ---: | --- | --- |"]
        for batch, trigger in [(challenge, "Signed challenge"), (restored, "Challenge ended"),
                               (expiry, "Primary record expired"), (backup, "Backup expired")]:
            lines.append(f"| {batch['tick']} | {trigger} | {len(batch['rechecked'])} | "
                         f"{', '.join(batch['reopened']) or '—'} | {', '.join(batch['becameReady']) or '—'} |")
        path = max((group["path"] for groups in expiry["paths"].values() for group in groups
                    if any(a["state"] == "expired" for a in group["alternatives"])), key=len)
        predicate = expiry["causes"][0]["pin"]["predicate"]
        lines += ["", f"At tick 20 the dependency path was **{' → '.join([predicate, *reversed(path)])}**. "
                  "The backup kept `alternative@1` ready for another 10 ticks. "
                  "The archive only referenced the decision and needed no recheck.", "",
                  f"All three original receipts replay at sequence {base['sequence']}. "
                  f"The three timer checks used sequence {backup['sequence']} throughout.", ""]
    lines += ["[Inspect the triggers, evidence references and decision paths](report.json). "
              "Readiness means the evidence meets the modeled review policy. Scientific validity and legal "
              "conclusions remain outside this demonstration.", ""]
    return "\n".join(lines)


def validate(directory, verify=False):
    path, roots_file = directory / "evidence.sqlite", directory / "roots.json"
    if not verify:
        directory.mkdir(parents=True)
        keys = {role: CryptoSigner.generate_ed25519() for role in ROLES.values()}
        roots = {"keys": {role: dict(id=k.public_key.keyid, key=k.public_key.to_dict()) for role, k in keys.items()}}
        write(roots_file, roots)
        exercise(path, roots, keys)
    roots = read(roots_file)
    with connect(path, readonly=True) as db:
        ledgers = {n: open_ledger(db, n, roots, DemoClock(30), readonly=True) for n in PROFILES}
        report = dict(schema="assurance.automatic-revalidation/1", synthetic=True, externallyAnchored=False,
                      engine=ledgers["research"].engine,
                      profiles={n: assess(ledger, n) for n, ledger in ledgers.items()})
    data, notes = directory / "report.json", directory / "report.md"
    if verify:
        require(encode(read(data)) == encode(report), "automatic report differs")
        require(notes.read_text(encoding="utf-8") == render(report), "automatic summary differs")
    else:
        data.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
        notes.write_text(render(report), encoding="utf-8")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    result = validate(args.directory, args.verify)
    for name, profile_result in result["profiles"].items():
        for batch in profile_result["batches"][1:]:
            print(name, batch["tick"], batch["mode"], "reopened", batch["reopened"],
                  "ready again", batch["becameReady"])
