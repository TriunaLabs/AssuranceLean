"""Encode the committed SQLite observations as closed Lean terms."""
import hashlib
import json
from pathlib import Path

CLAIMS = {"research": "research", "prior-use": "priorUse"}
ACTORS = {"alice", "bob"}
EVENTS = {"correctFirst", "correctSecond", "reassign", "withdraw", "second", "deadline", "republish"}


def number(n):
    if type(n) is not int or not 0 <= n < 2**63:
        raise ValueError("invalid numeric field")
    return str(n)


def option(n):
    return "none" if n is None else "some " + number(n)


def pair(value):
    if value is None:
        return "none"
    a, b = value
    return f"some ({number(a)}, {number(b)})"


def operation(op):
    if op == "notify":
        return ".notify"
    if op in EVENTS:
        return ".publish ." + op
    actor, action = op.split(".")
    if actor not in ACTORS or action not in {"read", "commit"}:
        raise ValueError("unknown operation")
    return f".{action} .{actor}"


def row(state):
    phase = state["phase"]
    copies = state["copies"]
    if phase not in {"pending", "approved", "reopened"} or set(copies) - ACTORS:
        raise ValueError("unknown state")
    data = state["data"]
    receipt = "none"
    if state["receipt"] is not None:
        actor, revision = state["receipt"]
        if actor not in ACTORS:
            raise ValueError("unknown signer")
        receipt = f"some (.{actor}, {number(revision)})"
    return (f"⟨.{phase}, {number(state['revision'])}, {number(data['tick'])}, "
            f"{pair(data['left'])}, {pair(data['right'])}, {option(copies.get('alice'))}, "
            f"{option(copies.get('bob'))}, {receipt}⟩")


def source(observations):
    lines = ["import Tests.StoreConformance", "", "set_option warningAsError true",
             "set_option maxRecDepth 4096", "set_option maxHeartbeats 12000000",
             "open StoreConformance ClaimExamples ConcurrentReview", ""]
    for name, claim in CLAIMS.items():
        p = observations["profiles"][name]
        namespace = "Store" + claim.capitalize()
        lines.append("namespace " + namespace)
        lines.extend(f"def s{i} : Row := {row(s)}" for i, s in enumerate(p["states"]))
        for i, (a, op, b) in enumerate(p["edges"]):
            lines.append(f"def e{i} : Edge := (s{number(a)}, {operation(op)}, s{number(b)})")
        for kind, count in [("schedule", 666), ("live", 28)]:
            episodes = [r for r in p["runs"] if r["episode"].startswith(kind + "-")]
            if [r["episode"] for r in episodes] != [f"{kind}-{i}" for i in range(count)]:
                raise ValueError("missing or reordered episode")
            chunks = []
            for start in range(0, count, 32):
                chunk = kind + str(start)
                chunks.append(chunk)
                encoded = ["[" + ", ".join("e" + number(i) for i in r["edges"]) + "]"
                           for r in episodes[start:start + 32]]
                lines.append(f"def {chunk} : List (List Edge) := [\n  " + ",\n  ".join(encoded) + "]")
            lines.append(f"def {kind} : List (List Edge) := [" + ", ".join(chunks) + "].flatten")
            lines.append(f"theorem {kind}_checked : {kind}.all (conforms {claim}) = true := by decide +kernel")
        lines += ["theorem complete : schedule.map operations = work := by decide +kernel",
                  "theorem live_legal : live.length = 28 ∧",
                  "    live.all (fun es => work.contains (operations es)) = true := by decide +kernel",
                  "run_cmd", "  Lean.Elab.Command.liftTermElabM do",
                  "    for name in [``schedule_checked, ``live_checked, ``complete, ``live_legal] do",
                  "      Assurance.Language.auditAxioms name", "end " + namespace, ""]
    return "\n".join(lines)


def generate(directory: Path):
    data = json.loads((directory / "observations.json").read_bytes())
    path = directory / "StoreReplay.lean"
    path.write_text(source(data), encoding="utf-8")
    return path


def summarize(directory: Path):
    data = json.loads((directory / "observations.json").read_bytes())
    lines = ["# SQLite review conformance", "",
             "Each profile replays the full Lean workload on independent SQLite connections. "
             "The live runs release two prepared reviewers and the evidence writer at a barrier. "
             "The tests recover the order from the database after closing all writer connections.", "",
             "| Profile | Controlled schedules | Live races | Committed operations | Distinct transitions |",
             "| --- | ---: | ---: | ---: | ---: |"]
    stats = {}
    outcomes = []
    for name, p in data["profiles"].items():
        live = [r for r in p["runs"] if r["episode"].startswith("live-")]
        count = sum(len(r["edges"]) for r in p["runs"])
        final = [p["states"][p["edges"][run["edges"][-1]][2]] for run in p["runs"]]
        approved = sum(s["phase"] == "approved" for s in final)
        retained = sum(s["phase"] == "reopened" and s["receipt"] is not None for s in final)
        blocked = sum(s["phase"] == "reopened" and s["receipt"] is None for s in final)
        outcomes.append(f"| {name} | {approved} | {retained} | {blocked} |")
        stats[name] = dict(scheduled=len(p["runs"]) - len(live), live=len(live), steps=count,
                           transitions=len(p["edges"]), liveOrders=len({tuple(r["edges"]) for r in live}),
                           forcedWriterFirst=sum(r["writerFirst"] for r in live),
                           approved=approved, reopenedWithReceipt=retained, reopenedWithoutReceipt=blocked)
        lines.append(f"| {name} | {stats[name]['scheduled']} | {len(live)} | {count} | {len(p['edges'])} |")
    lines += ["", "## Final state after reopening the database", "",
              "| Profile | Approved | Reopened, original receipt retained | Reopened before issuance |",
              "| --- | ---: | ---: | ---: |", *outcomes, "",
              "A retained receipt records a review that was valid when issued. "
              "It cannot authorize a reopened decision.", "",
              "Six live races per profile hold the writer lock until both reviewers attempt a commit. "
              "The other 22 let SQLite determine the order after both reviewers have read the ticket.", "",
              "Lean checked the initial state and both sides of each recorded operation against the "
              "selected workflow. The comparisons include record values, event IDs, tick, revision, "
              "phase, reviewer copies and the receipt issuer and revision.", "",
              "Fault controls exercised write rollback, duplicate attempts, isolated tokens, stale writers, "
              "a revision with identical values and a reader during an uncommitted withdrawal. "
              "These controls run in Python.", "",
              "The host supplies the ordered database observations. The proofs cover these histories. "
              "They assume trusted identities, a logical clock and a faithful export.", "",
              "[Lean replay](StoreReplay.lean) · [Database observations](observations.json) · "
              "[Validation](validation.json)", ""]
    files = ["observations.json", "StoreReplay.lean", "reviews.sqlite", "controls.sqlite"]
    result = dict(sqlite=data["sqlite"], profiles=stats, kernelChecked=["Tests.StoreConformance", "StoreReplay"],
                  sha256={f: hashlib.sha256((directory / f).read_bytes()).hexdigest() for f in files})
    (directory / "validation.json").write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    (directory / "report.md").write_text("\n".join(lines), encoding="utf-8")
    return stats
