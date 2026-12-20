"""Counterfactual planning for a frozen, authenticated ReviewDesk snapshot."""
import json
import os
import subprocess

from documents import nat
from records import digest, encode, require
from revalidation import PROJECT, decode_pin

GATE = PROJECT / ".lake/build/bin" / ("minimum_evidence.exe" if os.name == "nt" else "minimum_evidence")


def _ordered(desk, cases, targets):
    order = []
    seen = set()

    def visit(rule):
        if rule in seen:
            return
        seen.add(rule)
        for parent in desk.parents[rule]:
            if parent in cases and cases[parent]["receipt"] is None:
                visit(parent)
        order.append(rule)

    for name in targets:
        visit(name)
    return order


def _problem(desk, events, cases, order, tick):
    goals = []
    occupied = {}
    for event in events:
        pin = decode_pin(event["pin"], desk.ledger.policy.scope)
        occupied[pin.slot] = pin
    for name in order:
        groups = [[pin.wire() for pin in group] for _, group in desk.ledger.policy.paths[name]]
        remedy = desk._requirements(name, cases)
        for group in remedy:
            for wire in group:
                pin = decode_pin(wire, desk.ledger.policy.scope)
                require(occupied.get(pin.slot, pin) == pin, "follow-up revision bound to different bytes")
        goals.append(dict(name=name, needs=[p for p in desk.parents[name] if p in order],
                          opened=cases[name]["sequence"], original=groups, remedy=remedy))
    facts = [dict(pin=e["pin"], seq=e["seq"], kind=e["kind"], start=e["start"], expiry=e.get("expiry", 0))
             for e in events]
    return dict(goals=goals, atTime=tick, cutoff=len(events), facts=facts)


def search(problems, budget):
    nat(budget)
    if not problems:
        return []
    queries = [dict(problem=p, budget=budget) for p in problems]
    result = subprocess.run([str(GATE)], input=encode(queries) + b"\n", capture_output=True,
                            timeout=120, check=True)
    answers = []
    for problem, output in zip(problems, json.loads(result.stdout), strict=True):
        plans = output["plans"]
        status = ("budget-exceeded" if plans is None else "infeasible" if not plans else
                  "ready-for-review" if not plans[0] else "add-evidence")
        answers.append(dict(status=status, minimum=len(plans[0]) if plans else None,
                            order=[g["name"] for g in problem["goals"]], problem=problem, **output))
    return answers


def minimum_evidence(desk, *, budget=4096, joint=True):
    """Search all open cases, each including its open prerequisites, then optionally the entire queue."""
    with desk.db:
        desk.db.execute("BEGIN IMMEDIATE")
        batch, events, cases, _ = desk._replay()
        tick = desk.ledger.monitor._now()
        require(tick >= batch["tick"] and (batch["nextDue"] is None or tick < batch["nextDue"]),
                "deadline crossed while preparing review")
        names = sorted(n for n, case in cases.items() if case["receipt"] is None)
        targets = [[n] for n in names]
        if names and joint:
            targets.append(names)
        problems = [_problem(desk, events, cases, _ordered(desk, cases, group), tick) for group in targets]
        head = digest(encode(batch))
    # Release the transaction before the exponential search. No record or signature is simulated in SQLite.
    answers = search(problems, budget)
    return dict(scope=desk.scope, config=desk.config, head=head, tick=tick, cutoff=len(events),
                decisions=dict(zip(names, answers[:len(names)], strict=True)),
                joint=answers[-1] if names and joint else None)
