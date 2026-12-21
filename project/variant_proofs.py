"""Group identical SQLite traces, locate divergences and emit kernel replay certificates."""
from collections import defaultdict
from itertools import combinations
import hashlib
import json
from pathlib import Path

from concurrent_checks import PROFILES, decode
from store_proofs import CLAIMS, number, operation, row


def classify(name, before, after):
    receipt = after["receipt"]
    if before["receipt"] != receipt:
        if before["receipt"] is not None:
            return "overwritten"
        if receipt and receipt[1] != after["revision"]:
            return "stale"
    data = after["data"]
    a, b = data["left"], data["right"]
    if after["phase"] == "approved" and not (
            16 <= data["tick"] < 20 and a and b and a[0] == b[0] and
            (a[1], b[1]) == PROFILES[name][0]):
        return "unsupported"
    return None


def certificate(name, profiles, schedules, reference):
    """Lean checks the first differing prefix and first unsafe step separately."""
    claim = CLAIMS[name]
    states, edges = {}, {}
    lines, matrix = [], []
    traces, races = [], []
    results = []

    def state_id(s):
        text = row(s)
        if text not in states:
            states[text] = len(states)
        return states[text]

    def encode_runs(profile):
        lookup = [state_id(s) for s in profile["states"]]
        ids = []
        for a, event, b in profile["edges"]:
            key = (lookup[a], event, lookup[b])
            if key not in edges:
                edges[key] = len(edges)
            ids.append(edges[key])
        return [tuple(ids[j] for j in r["edges"]) for r in profile["runs"]]

    def edge_list(trace):
        return "[" + ", ".join("e" + number(j) for j in trace) + "]"

    baseline = encode_runs(reference)[:666]
    episodes = [f"schedule-{i}" for i in range(len(schedules))] + [f"live-{i}" for i in range(8)]
    for impl, profile in enumerate(profiles):
        encoded = encode_runs(profile)
        if [r["episode"] for r in profile["runs"]] != episodes:
            raise ValueError("incomplete experiment")
        initial = encoded[:len(schedules)]
        if impl == 0 and initial[:666] != baseline:
            raise ValueError("SQL control differs from separately executed store")
        lookup = {trace: i for i, trace in enumerate(initial)}
        # A live history must match one checked schedule, including every
        # observed state. Comparing only operation names could hide a race.
        recovered = encoded[len(schedules):]
        live = [lookup[trace] for trace in recovered]
        races.append("[" + ", ".join(f"({i}, {edge_list(es)})" for i, es in zip(live, recovered)) + "]")
        traces.append(initial)
        results.append(dict(live=live, differences={}, violations={}))

    rows = list(states)
    raw = {states[row(s)]: s for p in profiles for s in p["states"]}
    paths = list(edges)
    for i, ops in enumerate(schedules):
        groups = defaultdict(list)
        for impl, ts in enumerate(traces):
            groups[ts[i]].append(impl)
        entries = []
        for trace, impls in groups.items():
            if tuple(paths[j][1] for j in trace) != ops:
                raise ValueError("misordered SQL trace")
            difference = next((k for k, (a, b) in enumerate(zip(trace, traces[0][i]), 1) if a != b), 0)
            violation = "none"
            for impl in impls:
                if difference:
                    results[impl]["differences"][i] = difference
            for k, j in enumerate(trace, 1):
                a, _, b = paths[j]
                fault = classify(name, raw[a], raw[b])
                if fault:
                    violation = f"some ({k}, .{fault})"
                    for impl in impls:
                        results[impl]["violations"][i] = [k, fault]
                    break
            entries.append(f"⟨{impls}, {edge_list(trace)}, {difference}, {violation}⟩")
        matrix.append("[" + ", ".join(entries) + "]")
    targets = [i for i, result in enumerate(results) if result["violations"]]
    masks = {}
    for i in range(len(schedules)):
        found = frozenset(n for n in targets if i in results[n]["violations"])
        if found:
            masks.setdefault(found, i)
    cover = next(([masks[m] for m in subset] for size in range(1, len(masks) + 1)
                  for subset in combinations(masks, size) if len(set().union(*subset)) == len(targets)), [])
    if len(cover) != 2:
        raise ValueError("minimum diagnostic suite size changed")
    namespace = "SQL" + claim.capitalize()
    lines.append("namespace " + namespace)
    lines.extend(f"def s{i} : Row := {text}" for i, text in enumerate(rows))
    lines.extend(f"def e{i} : Edge := (s{a}, {operation(op)}, s{b})" for i, (a, op, b) in enumerate(paths))
    chunks = []
    for k in range(0, len(matrix), 16):
        chunks.append(f"block{k}")
        lines.append(f"def block{k} : List (List Group) := [\n  " +
                     ",\n  ".join(matrix[k:k+16]) + "]")
    lines += ["def matrix : List (List Group) := [" + ", ".join(chunks) + "].flatten",
              "def races : List (List (Nat × List Edge)) := [\n  " + ",\n  ".join(races) + "]",
              f"theorem checked : verified {claim} matrix = true := by decide +kernel",
              "theorem live_checked : liveMatches matrix races = true := by decide +kernel",
              f"theorem minimum : minimumPair matrix {targets} {cover[0]} {cover[1]} = true := by decide +kernel",
              "run_cmd Lean.Elab.Command.liftTermElabM do",
              "  Assurance.Language.auditAxioms ``checked",
              "  Assurance.Language.auditAxioms ``live_checked",
              "  Assurance.Language.auditAxioms ``minimum",
              "end " + namespace, ""]
    return lines, dict(variants=results, minimum=cover, exposed=targets)


def generate(directory: Path, observations: Path):
    schedules = list(map(decode, json.loads((directory / "work.json").read_bytes())))
    if len(schedules) != len(set(schedules)) or len(schedules) != 696:
        raise ValueError("unexpected workload")
    reference = json.loads(observations.read_bytes())["profiles"]
    files = [directory / f"sql-{i:02d}.json" for i in range(16)]
    cases = [json.loads(p.read_bytes()) for p in files]
    if len({(v["commit"], v["publish"]) for v in cases}) != len(files):
        raise ValueError("duplicate implementation")
    lines = ["import Tests.TransactionAlternatives", "", "set_option warningAsError true",
             "set_option maxRecDepth 4096", "set_option maxHeartbeats 24000000",
             "open StoreConformance ClaimExamples ConcurrentReview TransactionAlternatives", ""]
    results = {}
    for name in CLAIMS:
        block, results[name] = certificate(name, [v["profiles"][name] for v in cases], schedules, reference[name])
        lines.extend(block)
    replay = directory / "VariantReplay.lean"
    replay.write_text("\n".join(lines), encoding="utf-8")
    findings = dict(schedules=schedules, profiles=results, implementations=[
        dict(id=i, plan=case["plan"], commit=case["commit"], publish=case["publish"],
             observationSha256=hashlib.sha256(files[i].read_bytes()).hexdigest())
        for i, case in enumerate(cases)])
    (directory / "findings.json").write_text(json.dumps(findings, indent=2) + "\n", encoding="utf-8")
    return replay


def summarize(directory: Path):
    data = json.loads((directory / "findings.json").read_bytes())
    schedules = data["schedules"]
    lines = ["# Which transactions expose defects?", "",
             "Each implementation ran 696 controlled schedules and eight live races per profile. "
             "SQL 00 is the unchanged control. Differences count schedules that depart from the model. "
             "Unsafe counts include a stale or overwritten receipt or an unsupported approval at any step.",
             "", "Schedule IDs start at zero. Step numbers start at one. Live counts are separate. "
             "Lean checked that each live history matched a controlled run by implementation, operations and states.", ""]
    titles = {"research": ("Research", "cohort 1 and count 12 on the same run"),
              "prior-use": ("Prior commercial use", "operation 8 and an effect on build 42 in the same transaction")}
    summary = {}
    for name, (title, evidence) in titles.items():
        profile = data["profiles"][name]
        variants = profile["variants"]
        matching = [i for i, v in enumerate(variants) if not v["differences"]]
        if matching != [0, 2, 4] or variants[0]["violations"] or len(profile["exposed"]) != 13:
            raise ValueError(f"unexpected implementation coverage for {name}")
        for i in (8, 10):
            v = variants[i]
            if (len(v["violations"]) != 8 or any(int(k) < 666 for k in v["differences"])
                    or any(f != "stale" for _, f in v["violations"].values())):
                raise ValueError(f"same-value republication regression changed for SQL {i}")
        summary[name] = dict(matching=matching, exposed=profile["exposed"], minimum=profile["minimum"],
                             controlled=len(variants) * len(schedules), live=sum(len(v["live"]) for v in variants))
        lines += [f"## {title}", "", f"The claim needs {evidence}. The minimum set below exposes "
                  f"all {len(profile['exposed'])} unsafe implementations. No single schedule suffices.", ""]
        for sid in profile["minimum"]:
            lines += [f"### Schedule {sid}", "", " → ".join(schedules[sid]), ""]
            by_fault = defaultdict(list)
            for i, variant in enumerate(variants):
                issue = variant["violations"].get(str(sid))
                if issue:
                    by_fault[tuple(issue)].append(f"{i:02d}")
            for (step, fault), ids in sorted(by_fault.items()):
                lines.append(f"- Step {step} first shows **{fault}** for SQL {', '.join(ids)}.")
            lines.append("")
        lines += ["| SQL | Revision | Pending | Preserve receipt | Atomic reopen | Differences | "
                  "Unsafe original 666 | Unsafe new 30 | Unsafe total | Unsafe live |",
                  "| --- | --- | --- | --- | --- | ---: | ---: | ---: | ---: | ---: |"]
        for i, v in enumerate(variants):
            plan = data["implementations"][i]["plan"]
            switches = " | ".join("yes" if plan[k] else "no" for k in ("revision", "pending", "preserve", "atomic"))
            faults = v["violations"]
            old = sum(int(k) < 666 for k in faults)
            live = sum(str(k) in faults for k in v["live"])
            lines.append(f"| [{i:02d}](sql-{i:02d}.json) | {switches} | {len(v['differences'])} | "
                         f"{old} | {len(faults)-old} | {len(faults)} | {live} |")
        lines.append("")
    lines += ["Lean checks the first differing prefix and first safety failure separately. "
              "These results cover the observed histories of this SQL family under synthetic inputs. "
              "They rely on faithful recording and export.", "",
              "[All schedules and findings](findings.json) · [Lean replay](VariantReplay.lean) · "
              "[Validation](validation.json)", ""]
    (directory / "report.md").write_text("\n".join(lines), encoding="utf-8")
    files = ["work.json", "findings.json", "VariantReplay.lean", "report.md"]
    validation = dict(kernelChecked=["Tests.TransactionAlternatives", "VariantReplay"], profiles=summary,
                      sha256={f: hashlib.sha256((directory / f).read_bytes()).hexdigest() for f in files})
    (directory / "validation.json").write_text(json.dumps(validation, indent=2) + "\n", encoding="utf-8")
    return summary
