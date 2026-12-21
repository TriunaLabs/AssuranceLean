"""Generate Lean certificates from the proposed repairs and fresh SQLite observations."""
from collections import Counter
import hashlib
import json
from pathlib import Path

from store_proofs import CLAIMS, number, operation, row

FIELDS = {"revision": "compare the revision", "pending": "require pending",
          "preserve": "preserve the first receipt", "atomic": "reopen atomically"}


def encode_solutions(solutions):
    rows, examples, cheaper = [], [], []
    for s in solutions:
        i = number(s["source"])
        w = s["witness"]
        if w["fault"] not in {"unsupported", "overwritten", "stale"}:
            raise ValueError("unknown fault")
        examples.append(f"({i}, {number(w['schedule'])}, {number(w['step'])}, .{w['fault']})")
        patches = []
        for p in s["alternatives"]:
            if not all(k in FIELDS for k in p["edits"]):
                raise ValueError("unknown edit")
            edits = ", ".join("." + k for k in p["edits"])
            patches.append(f"({number(p['target'])}, [{edits}])")
        rows.append(f"({i}, {number(s['cost'])}, [{', '.join(patches)}])")
        cheaper.append("[" + ", ".join(map(number, s["cheaperRejected"])) + "]")
    return ["def proposals : List Solution := [\n  " + ",\n  ".join(rows) + "]",
            "def failures : List (Nat × Nat × Nat × Fault) := [\n  " + ",\n  ".join(examples) + "]",
            "def cheaper : List (List Nat) := [" + ", ".join(cheaper) + "]"]


def encode_observations(name, solutions, observations):
    targets = sorted({p["target"] for s in solutions for p in s["alternatives"]})
    return encode_replays(name, targets, observations)


def encode_replays(name, targets, observations):
    states, edges, definitions, replays = {}, {}, [], []
    shared = {}
    expected = [f"schedule-{i}" for i in range(696)] + [f"live-{i}" for i in range(8)]
    for j in targets:
        profile = observations[j]["profiles"][name]
        if [r["episode"] for r in profile["runs"]] != expected:
            raise ValueError("incomplete fresh replay")
        ids = []
        for state in profile["states"]:
            text = row(state)
            ids.append(states.setdefault(text, len(states)))
        refs = []
        for a, op, b in profile["edges"]:
            text = f"(s{ids[a]}, {operation(op)}, s{ids[b]})"
            refs.append("e" + str(edges.setdefault(text, len(edges))))
        runs = ["[" + ", ".join(refs[k] for k in r["edges"]) + "]" for r in profile["runs"]]
        controls = runs[:696]
        # The lookup proposes a matching controlled schedule. Lean checks
        # the exact edge list from the independently recovered live history.
        lookup = {trace: i for i, trace in enumerate(controls)}
        live = [f"({lookup[trace]}, {trace})" for trace in runs[696:]]
        key = tuple(controls)
        if key not in shared:
            chunks = []
            for start in range(0, len(controls), 32):
                chunk = f"run{j}_{start}"
                chunks.append(chunk)
                definitions.append(f"def {chunk} : List (List Edge) := [\n  " +
                                   ",\n  ".join(controls[start:start+32]) + "]")
            shared[key] = f"histories{j}"
            definitions.append(f"def histories{j} : List (List Edge) := [{', '.join(chunks)}].flatten")
        replays.append(f"⟨{j}, {shared[key]}, [{', '.join(live)}]⟩")
    return ([f"def s{i} : Row := {text}" for text, i in states.items()] +
            [f"def e{i} : Edge := {text}" for text, i in edges.items()] +
            definitions + ["def fresh : List Replay := [\n  " + ",\n  ".join(replays) + "]"])


def generate(directory: Path):
    data = json.loads((directory / "repairs.json").read_bytes())
    lines = ["import VariantReplay", "import Tests.TransactionRepairs", "",
             "set_option warningAsError true", "set_option maxRecDepth 4096",
             "set_option maxHeartbeats 24000000",
             "open ClaimExamples TransactionAlternatives StoreConformance TransactionRepairs", ""]
    observations = {}
    for target in data["targets"]:
        j = target["id"]
        observed = json.loads((directory / f"repaired-{j:02d}.json").read_bytes())
        if any(observed[k] != target[k] for k in ("plan", "commit", "publish")):
            raise ValueError("replayed SQL differs from synthesized patch")
        observations[j] = observed
    for name, claim in CLAIMS.items():
        namespace = "Repairs" + claim.capitalize()
        matrix = "SQL" + claim.capitalize() + ".matrix"
        solutions = data["profiles"][name]
        lines.append("namespace " + namespace)
        lines.extend(encode_solutions(solutions))
        lines.extend(encode_observations(name, solutions, observations))
        lines += [f"theorem optimal : checkAll (passing {matrix}) proposals = true := by decide +kernel",
                  f"theorem rejected : witnesses {matrix} proposals failures = true := by decide +kernel",
                  "theorem lower_cost : proposals.map (fun s => family.filter (fun dst =>",
                  "    (changes s.1 dst).length < s.2.1)) = cheaper := by decide +kernel",
                  f"theorem replayed : rechecked {claim} proposals fresh = true := by decide +kernel",
                  "run_cmd Lean.Elab.Command.liftTermElabM do",
                  "  for thm in [``optimal, ``rejected, ``lower_cost, ``replayed] do",
                  "    Assurance.Language.auditAxioms thm", "end " + namespace, ""]
    path = directory / "RepairReplay.lean"
    path.write_text("\n".join(lines), encoding="utf-8")
    return path


def summarize(directory: Path, variants: Path):
    data = json.loads((directory / "repairs.json").read_bytes())
    lines = ["# Minimum repairs for concurrent reviews", "",
             "One edit changes one SQL choice. Each listed target matches the reference on all 696 "
             "controlled schedules. Each distinct target ran again in a fresh store with eight additional "
             "live races per profile. Lean checked the complete minimum sets and the new executions.", "",
             "A witness identifies a failing schedule and step before repair. Schedule IDs start at zero "
             "and steps at one. The cheaper column includes leaving the source unchanged. Each cheaper "
             "design has its own witness in the same table.", ""]
    summary = {}
    for name, title in [("research", "Research"), ("prior-use", "Prior commercial use")]:
        solutions = data["profiles"][name]
        costs = Counter(s["cost"] for s in solutions)
        total = sum(len(s["alternatives"]) for s in solutions)
        ids = sorted({p["target"] for s in solutions for p in s["alternatives"]})
        if costs != {1: 7, 2: 5, 3: 1} or total != 17 or ids != [0, 2, 4]:
            raise ValueError(f"unexpected repair coverage for {name}")
        summary[name] = dict(sources=len(solutions), repairs=total, minimumCosts=dict(costs),
                             targets=ids, controlled=696 * len(ids), live=8 * len(ids))
        lines += [f"## {title}", "", f"The search found {total} minimum repairs for {len(solutions)} designs. "
                  f"{costs[1]} need one edit, {costs[2]} need two and {costs[3]} needs three.", "",
                  "| SQL | Original witness | Cost | All minimum repairs | Cheaper designs ruled out |",
                  "| --- | --- | ---: | --- | --- |"]
        for s in solutions:
            w = s["witness"]
            actions = []
            for p in s["alternatives"]:
                j = p["target"]
                action = " + ".join(FIELDS[k] for k in p["edits"])
                actions.append(f"{action} → [{j:02d}](repaired-{j:02d}.json)")
            cheaper = ", ".join(f"{j:02d}" for j in s["cheaperRejected"])
            lines.append(f"| {s['source']:02d} | {w['schedule']}, step {w['step']} ({w['fault']}) | "
                         f"{s['cost']} | {'<br>or '.join(actions)} | {cheaper} |")
        lines.append("")
    lines += ["The result is bounded to these four choices and the observed synthetic histories. "
              "It assumes accurate execution and export of the SQL. No production transaction was changed.", "",
              "[Repair edits and SQL](repairs.json) · [Lean replay](RepairReplay.lean) · "
              "[Validation](validation.json) · [Original schedules](../variants/report.md)", ""]
    (directory / "report.md").write_text("\n".join(lines), encoding="utf-8")
    files = ["repairs.json", "RepairReplay.lean", "report.md"] + [
        f"repaired-{t['id']:02d}.json" for t in data["targets"]]
    def digest(path):
        return hashlib.sha256(path.read_bytes()).hexdigest()
    validation = dict(kernelChecked=["Tests.TransactionRepairs", "VariantReplay", "RepairReplay"],
                      profiles=summary, sha256={f: digest(directory / f) for f in files},
                      inputs={f: digest(variants / f) for f in ["VariantReplay.lean", "findings.json", "work.json"]})
    (directory / "validation.json").write_text(json.dumps(validation, indent=2) + "\n", encoding="utf-8")
    return summary
