"""Derive review duties from failed direct and inherited requirements at journal boundaries."""
import json
from copy import deepcopy
import os
import subprocess

from records import digest, encode, require
from revalidation import PROJECT

GATE = PROJECT / ".lake/build/bin" / ("derive_obligations.exe" if os.name == "nt" else "derive_obligations")


class Derivation:
    def __init__(self, policy, catalog):
        self.policy = policy
        self.graph = [dict(name=r.name, groups=[[p.wire() for p in g] for g in r.groups],
                           parents=list(r.requires), mentions=list(r.mentions))
                      for r in sorted(policy.rules.values(), key=lambda r: r.name)]
        slots = dict(policy.slots)
        for pin in catalog:
            require(pin.scope == policy.scope, "foreign evidence catalogue")
            require(slots.setdefault(pin.slot, pin) == pin, "conflicting catalogue revision")
        self.catalog = sorted((pin.wire() for pin in set(catalog)), key=encode)
        self.config = dict(version="derived/1", engine=digest(GATE.read_bytes()), catalog=self.catalog)
        self._cache = {}

    def snapshot(self, batch, events):
        facts = [dict(pin=e["pin"], seq=e["seq"], kind=e["kind"], start=e["start"], expiry=e.get("expiry", 0))
                 for e in events[:batch["sequence"]]]
        return dict(graph=self.graph, facts=facts, cutoff=batch["sequence"], atTime=batch["tick"],
                    catalog=self.catalog)

    def infer(self, batch, events):
        key = batch["evidenceHead"], batch["tick"]
        if key not in self._cache:
            snapshot = self.snapshot(batch, events)
            proc = subprocess.run([str(GATE)], input=encode(snapshot) + b"\n", capture_output=True,
                                  timeout=120, check=True)
            rows = json.loads(proc.stdout)
            require(set(rows) == set(self.policy.rules), "incomplete derivation")
            for rule, row in rows.items():
                expected = [dict(route=list(path), group=[p.wire() for p in group])
                            for path, group in self.policy.paths[rule]]
                require(row["paths"] == expected, "Lean and host dependency paths disagree")
                require(bool(row["duties"]) != batch["ready"][rule], "Lean and monitor disagree")
            self._cache[key] = rows
        # Queue and plan consumers may edit their views. Keep the verified result private.
        return deepcopy(self._cache[key])

    def update(self, batch, events, cases, previous, reviewed):
        names = [n for n, c in cases.items() if c["receipt"] is None and
                 (n in batch["rechecked"] or c["opening"] == batch["number"])]
        if not names:
            return
        rows = self.infer(batch, events)
        for name in names:
            case = cases[name]
            old = previous.get(name)
            current = rows[name]["duties"]
            # Pending obligations survive the end of a conflict. A lost inspection on a
            # closed case must be replaced even when the original policy is still ready.
            prior = old["duties"] if old else []
            if name in reviewed and current:
                # A simultaneous base failure must not hide an expired follow-up on a different path.
                prior = [d for d, check in zip(prior, reviewed[name]["followUp"], strict=True) if not check["met"]]
            merged = {encode(d["path"]): d for d in prior}
            added = False
            for duty in current:
                key = encode(duty["path"])
                if key not in merged:
                    added = True
                    merged[key] = dict(**duty, discovered=batch["number"], causes=[
                        cause for cause in batch["causes"] if cause["pin"] in duty["path"]["group"]])
            if added and case["opening"] != batch["number"]:
                # An additional failure while already blocked starts a fresh combined review.
                case = dict(opening=batch["number"], sequence=batch["sequence"], tick=batch["tick"],
                            cause=batch["causes"], receipt=None)
            cases[name] = dict(case, duties=list(merged.values()))
