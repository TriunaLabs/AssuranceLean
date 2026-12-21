"""Independent schedule oracle and report for Tests.ConcurrentAdequacy."""
from itertools import combinations
import json

RULES = ("revision", "once", "atomicReopen", "recheck")
LOSSES = ("correctFirst", "correctSecond", "reassign", "withdraw", "deadline")
PROFILES = {"research": ((1, 12), (2, 13)), "prior-use": ((8, 42), (9, 41))}
CATEGORIES = ("unsafe", "unsupported", "duplicate", "stale")


def decode(operations):
    def name(op):
        if op == "notify":
            return op
        (kind, fields), = op.items()
        if kind == "publish":
            return fields["event"]
        return fields["actor"] + "." + kind
    return tuple(map(name, operations))


def schedules():
    """Choose reviewer positions directly. Remaining positions belong to the writer."""
    for writer in [(), *((x, "notify") for x in LOSSES), ("withdraw", "notify", "second")]:
        positions = range(4 + len(writer))
        for ar, ac in combinations(positions, 2):
            for br, bc in combinations([k for k in positions if k not in (ar, ac)], 2):
                steps = {ar: "alice.read", ac: "alice.commit", br: "bob.read", bc: "bob.commit"}
                other = iter(writer)
                yield tuple(steps[i] if i in steps else next(other) for i in positions)


def replay(profile, sequence, rules):
    expected, other = PROFILES[profile]
    records = [(1, expected[0]), (1, expected[1])]
    live = True
    phase = "pending"
    copies = {}
    version = writes = 0
    violations = {}

    def supported():
        a, b = records
        return bool(live and b and a[0] == b[0] and (a[1], b[1]) == expected)

    for i, event in enumerate(sequence, 1):
        if "." in event:
            actor, attempt = event.split(".")
            if attempt == "read":
                if phase == "pending" and supported():
                    copies[actor] = version
            elif actor in copies:
                saved = copies.pop(actor)
                if not (("revision" in rules and saved != version) or ("once" in rules and writes)
                        or ("recheck" in rules and not supported())):
                    phase = "approved"
                    writes += 1
                    if saved != version:
                        violations.setdefault("stale", i)
                    if writes > 1:
                        violations.setdefault("duplicate", i)
        else:
            if event != "notify":
                version += 1
                if event == "correctFirst":
                    records[0] = (1, other[0])
                elif event == "correctSecond":
                    records[1] = (1, other[1])
                elif event == "reassign":
                    records[1] = (2, expected[1])
                elif event == "withdraw":
                    records[1] = None
                elif event == "second":
                    records[1] = (1, expected[1])
                elif event == "deadline":
                    live = False
                else:
                    raise ValueError(event)
            if (event == "notify" or "atomicReopen" in rules) and not supported():
                phase = "reopened"
        if phase == "approved" and not supported():
            violations.setdefault("unsupported", i)
    if violations:
        violations["unsafe"] = min(violations.values())
    return violations, writes


def minima(candidates):
    size = min(map(len, candidates))
    return {frozenset(cs) for cs in candidates if len(cs) == size}


def verify(name, work, result):
    accepted = {"solutions": [], "supportOnly": []}
    baseline = []
    for size in range(len(RULES) + 1):
        for rules in combinations(RULES, size):
            outcomes = [replay(name, es, rules) for es in work]
            if not rules:
                baseline = [issues for issues, _ in outcomes]
            controls = [writes for es, (_, writes) in zip(work, outcomes) if len(es) == 4]
            if all(n == 1 for n in controls) and not any(issues for issues, _ in outcomes):
                accepted["solutions"].append(rules)
            if all(controls) and not any("unsupported" in issues for issues, _ in outcomes):
                accepted["supportOnly"].append(rules)
    for key in accepted:
        proposed = {frozenset(cs) for cs in result[key]}
        if proposed != minima(accepted[key]):
            raise ValueError(f"{name} minimum differs for {key}")
    for category in CATEGORIES:
        if result[category] != [i for i, issues in enumerate(baseline) if category in issues]:
            raise ValueError(f"{name} schedule classification differs for {category}")
    selected, = result["solutions"]
    if {rule for rule, _ in result["witnesses"]} != set(selected):
        raise ValueError("missing omission witness")
    examples = {}
    for rule, raw in result["witnesses"]:
        es = decode(raw)
        issues, _ = replay(name, es, set(RULES) - {rule})
        if es not in work or not issues or replay(name, es, selected)[0]:
            raise ValueError(f"invalid {rule} witness")
        examples[rule] = dict(events=es, violations=issues)
    result["examples"] = examples
    return {key: len(result[key]) for key in CATEGORIES}


def check_schedules(data, output):
    work = list(map(decode, data["work"]))
    if len(set(work)) != len(work) or set(work) != set(schedules()):
        raise ValueError("Lean and independent schedule enumerations differ")
    counts = {name: verify(name, work, data[name]) for name in PROFILES}
    lines = ["# Concurrent review", "",
             f"Each profile has {len(work)} order-preserving schedules. Each reviewer reads and attempts "
             "to commit one shared ticket. The writer can change the records and notify the monitor later. "
             "A violation at any prefix counts even if a later notification repairs the visible state.", "",
             "| Profile | Unsafe | Unsupported | Stale receipt | Duplicate receipt |", "| --- | ---: | ---: | ---: | ---: |"]
    for name, row in counts.items():
        lines.append(f"| {name} | {row['unsafe']} | {row['unsupported']} | {row['stale']} | {row['duplicate']} |")
    lines += ["", "Categories overlap. All six schedules without a writer must still approve. "
              "The full contract requires exactly one receipt on those schedules.", ""]
    for name in PROFILES:
        result = data[name]
        lines += [f"## {name}", "", "**Full minimum** — " + ", ".join(result["solutions"][0]),
                  "", "**Support alone** — " + " or ".join(" + ".join(cs) for cs in result["supportOnly"]),
                  "", "Each example enables every rule except the named omission. The failing step is bold.", ""]
        for rule, sample in result["examples"].items():
            steps = list(sample["events"])
            i = sample["violations"]["unsafe"] - 1
            steps[i] = "**" + steps[i] + "**"
            cause = ", ".join(k for k in sample["violations"] if k != "unsafe")
            lines += [f"- Without `{rule}` ({cause}) — " + " → ".join(steps)]
        lines.append("")
    lines += ["The `second` event restores the original second record under a new revision. "
              "The models assume an atomic step for each selected check and its write, a monotone revision, "
              "and one ticket. They do not verify a database or service implementation.", "",
              "[Schedules and zero-based result indices](concurrent.json) · [Validation](validation.json)", ""]
    (output / "concurrent.json").write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    (output / "concurrent.md").write_text("\n".join(lines), encoding="utf-8")
    return counts
