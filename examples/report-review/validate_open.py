"""Check report disclosure and model invocation after dispatch, expiry and revocation."""
import argparse
from contextlib import closing
import json
from pathlib import Path
import sqlite3
from unittest.mock import patch

import local_model
import review
from validate import HERE, call, save


def command(*args):
    return json.loads(call(*args).stdout)


def check_open(db, tick, expected, proposal):
    result = command("open", db, "review-1")
    if (result["decision"], result["tick"]) != (expected, tick):
        raise AssertionError(result)
    allowed = expected == "opened"
    if allowed:
        if result["packet"]["report"] != proposal:
            raise AssertionError("unexpected report content")
    elif set(result) != {"operation", "tick", "decision"}:
        raise AssertionError("denial contained extra fields")

    # Exercise the reviewer's normal entry point with an observable model transport.
    with patch.object(local_model, "generate", return_value={"assessment": "fixture"}) as transport:
        answer = local_model.review_delivered("fixture", db, "review-1")
        if allowed:
            transport.assert_called_once()
            if proposal["summary"] not in transport.call_args.args[1]:
                raise AssertionError("reviewer prompt omitted report")
        else:
            transport.assert_not_called()
            if answer != result:
                raise AssertionError("reviewer denial differs from the host")
    listing = command("inbox", db)
    if listing != [{"operation": "review-1"}]:
        raise AssertionError("listing must contain only the historical delivery ID")
    with closing(sqlite3.connect(db.resolve().as_uri() + "?mode=ro", uri=True)) as reader:
        state = review.snapshot(reader)
    if state != {"reserved": 9, "deliveries": 1}:
        raise AssertionError(state)
    return dict(tick=tick, decision=expected, packetReleased=allowed,
                modelCalls=transport.call_count, **state)


def run(out):
    out.mkdir(parents=True, exist_ok=False)
    proposal = json.loads((HERE / "proposal.json").read_bytes())
    results = {}
    for label in ("expiry", "revocation"):
        db = out / (label + ".sqlite")
        call("init", db, "--manual-clock")
        dispatch = command("submit", db, "review-1", "--proposal", HERE / "proposal.json")
        if dispatch["decision"] != "dispatch":
            raise AssertionError(dispatch)
        command("advance", db, 7)
        before = check_open(db, 7, "opened", proposal)
        if label == "expiry":
            command("advance", db, 8)
            after = check_open(db, 8, "expired", proposal)
        else:
            command("revoke", db, "review-1")
            command("revoke", db, "review-1")
            if command("submit", db, "review-1", "--proposal", HERE / "proposal.json")["decision"] != "replay":
                raise AssertionError("expected a historical dispatch replay")
            after = check_open(db, 7, "revoked", proposal)
        results[label] = dict(dispatch=dispatch, before=before, after=after)
    # Drive the normal wall clock across expiry while the Lean gate is running.
    db = out / "wall.sqlite"
    origin = 1000000
    with patch.object(review.time, "time", return_value=origin):
        review.initialize(db)
        dispatched = review.submit(db, "review-1", proposal)
        if dispatched["decision"] != "dispatch":
            raise AssertionError(dispatched)
    with patch.object(review.time, "time", side_effect=[origin+239, origin+240, origin+240, origin+240]):
        crossed = review.open_report(db, "review-1")
    if crossed != {"operation": "review-1", "tick": 8, "decision": "expired"}:
        raise AssertionError("expiry during checking released a packet")
    results["wallClockCrossing"] = crossed
    save(out / "results.json", results)
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    run(parser.parse_args().output.resolve())
