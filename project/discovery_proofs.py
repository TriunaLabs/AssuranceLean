"""Bind discovered requirements to the previous replay and check candidate repairs."""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path

from knowledge_proofs import boolean, literal, read, sha
from requirement_proofs import ACTORS, observation
from semantic_proofs import program
from store_proofs import number
from universal_proofs import query
from universal_repair_proofs import EDITS, PROFILES


def grant(value):
    phase, support, spent = value
    if phase not in ("approved", "reopened"):
        raise ValueError("unknown inspection phase")
    return f"(.{phase}, {boolean(support)}, {boolean(spent)})"


def failure(claim, context, trial):
    revision, calls = 0, []
    g = grant(context)
    for op in trial["path"]:
        if op == "inspect":
            calls.append(f".inspect {g} 1")
        elif op in ("withdraw", "second"):
            data = f"(opening {claim})" if op == "second" else f"(lost {claim})"
            calls.append(f".old (.ordinary (.publish {revision} {data}))")
            revision += 1
        elif op == "reconsider":
            calls.append(f".old (.reconsider {revision})")
            revision += 1
        else:
            who, kind = op.split(".")
            if kind not in ("read", "commit"):
                raise ValueError("unexpected operation")
            auth = " true" if kind == "commit" else ""
            calls.append(f".old (.ordinary (.{kind} {ACTORS[who]}{auth}))")
    required = ", ".join(map(observation, trial["required"]))
    actual = ", ".join(map(observation, trial["actual"]))
    return f"⟨{g}, [{', '.join(calls)}], [{required}], [{actual}]⟩"


def finding(data, case, claim):
    original = data["programs"][case["original"]]
    src = original["program"]
    patch = case["patch"]
    dest = data["programs"][patch["target"]]
    if original["failures"] != case["broken"] or dest["failures"]:
        raise ValueError("inconsistent trials")
    failures = ", ".join(failure(claim, data["grants"][i], original["trials"][i])
                         for i in case["broken"])
    name = patch["edit"]
    if isinstance(src, list):
        if name is not None and name not in EDITS:
            raise ValueError("unknown query edit")
        code = ".sql " + query(src)
        target = ".inl (" + ", ".join(map(literal, dest["program"])) + ")"
        edit = ".row ." + name if name else ""
    else:
        if name not in (None, "moved", "spent", "approved", "reopened"):
            raise ValueError("unknown veto")
        code = ".log " + program(src)
        target = ".inr " + program(dest["program"])
        edit = ".veto ." + name if name else ""
    return f"⟨{number(case['id'])}, {code}, [{failures}], [{edit}], {target}⟩"


def generate(directory: Path, evolution: Path):
    v = read(evolution / "validation.json")
    if "EvolutionReplay" not in v["kernelChecked"] or any(
            sha(evolution / f) != h for f, h in v["sha256"].items()):
        raise ValueError("changed requirement evolution evidence")
    lines = ["import EvolutionReplay", "import Tests.RequirementDiscovery",
             "set_option warningAsError true", "set_option maxRecDepth 8192",
             "set_option maxHeartbeats 64000000", "open InspectReview ClaimExamples UniversalReview",
             "namespace DiscoveryReplay",
             "def lost (a : Claim) : Temporal.Snapshot :=",
             "  let d := opening a", "  {d with evidence := {d.evidence with right := none}}"]
    proofs = []
    for name, label, _, claim in PROFILES:
        data = read(directory / (name+".json"))
        entries = [finding(data, c, claim) for c in data["cases"]]
        prev = "EvolutionReplay."+label
        lines += ["namespace "+label,
                  "def ids : List Nat := [" + ", ".join(map(number, data["priorTargets"])) + "]",
                  "def picks : List Nat := [" + ", ".join(map(number, data["priorSelections"])) + "]",
                  "def findings : List Finding := [\n  " + ",\n  ".join(entries) + "]",
                  f"theorem discovered : coverage findings {prev}.assessments ids picks = true ∧",
                  f"    ∀ f ∈ findings, justified {claim} f :=",
                  f"  InspectReview.batch {claim} findings {prev}.assessments ids picks",
                  "    (by decide +kernel) (by decide +kernel)", "end "+label]
        proofs += [label+".discovered", prev+".evolved"]
    lines += ["run_cmd Lean.Elab.Command.liftTermElabM do",
              "  for thm in [" + ", ".join("``"+p for p in proofs) + "] do",
              "    Assurance.Language.auditAxioms thm", "end DiscoveryReplay", ""]
    path = directory / "DiscoveryReplay.lean"
    path.write_text("\n".join(lines), encoding="utf-8")
    return path


def summarize(directory: Path, evolution: Path):
    profiles, migration = {}, {}
    lines = ["# Discovered inspection requirements", "",
             "Each grant lets a reviewer inspect a non-pending case with a revision-bound ticket. "
             "Only pending reviews can be approved. A permission bundle needs a repair exactly when "
             "it includes a breaking grant for that program.", "",
             "[Research](research.json) · [Prior commercial use](prior-use.json) · "
             "[Replacement programs](migration.json) · [Lean proof](DiscoveryReplay.lean) · "
             "[Hashes](validation.json)"]
    for name, *_ in PROFILES:
        data = read(directory / (name+".json"))
        cases, programs, grants = data["cases"], data["programs"], data["grants"]
        previous = read(evolution / (name+".json"))
        indices = range(len(grants))
        groups = [list(g) for n in range(len(grants)+1) for g in combinations(indices, n)]
        expected = [dict(grants=g, affected=[c["id"] for c in cases if set(g).intersection(c["broken"])])
                    for g in groups]
        if data["profile"] != name or data["bundles"] != expected:
            raise ValueError("incomplete or inconsistent grant combinations")
        changed = [c for c in cases if c["broken"]]
        failed = {c["id"] for c in changed}
        picks = set(data["priorSelections"])
        affected = [c["priorId"] for c, i in zip(previous["cases"], data["priorSelections"], strict=True)
                    if i in failed]
        edits = Counter(c["patch"]["edit"] for c in changed)
        broken = sorted({i for c in changed for i in c["broken"]})
        broken_groups = sum(bool(b["affected"]) for b in expected)
        # Regression expectations are downstream of the search and the kernel.
        if (len(grants), len(cases), len(failed), len(picks), len(picks & failed), len(affected),
                len(broken), broken_groups, edits) != (5, 70, 38, 54, 32, 36, 2, 24, {"pending": 32, "reopened": 6}):
            raise ValueError("inspection benchmark changed")
        domain = "Research" if name == "research" else "Prior commercial use"
        profiles[name] = dict(verified=len(cases), failed=sorted(failed), selectedFailures=sorted(picks & failed),
                              affectedSources=affected, breakingGrants=[grants[i] for i in broken],
                              breakingBundles=broken_groups, repairs=dict(edits))
        lines += ["", "## "+domain, "",
                  f"Of {len(cases)} verified programs, {len(failed)} fail under at least one change. "
                  f"Of {len(groups)-1} nonempty combinations, {broken_groups} invalidate a program.", "",
                  "| Grant | Phase | Supported | Receipt | Failures | Example trace |",
                  "| ---: | --- | --- | --- | ---: | --- |"]
        for i, (phase, support, spent) in enumerate(grants):
            failures = [c for c in changed if i in c["broken"]]
            trial = programs[(failures or cases)[0]["original"]]["trials"][i]
            path = " → ".join("restore" if x == "second" else x for x in trial["path"])
            lines.append(f"| {i} | {phase} | {support} | {spent} | {len(failures)} | {path} |")
        lines += ["", f"{len(picks & failed)} of {len(picks)} previously selected programs fail. "
                  "Affected source IDs from the previous migration file are " + ", ".join(map(str, affected)) + ".",
                  "", "### Affected programs in the evolution catalog", "",
                  "| Target ID | Selected before | Breaking grants | Minimum repair |",
                  "| ---: | --- | --- | --- |"]
        migration[name] = {}
        for c in changed:
            idx, patch = c["id"], c["patch"]
            migration[name][str(idx)] = dict(whenAny=[grants[i] for i in c["broken"]],
                                              edit=patch["edit"], program=programs[patch["target"]]["program"])
            repair = "Require pending" if patch["edit"] == "pending" else "Veto reopened"
            lines.append(f"| {idx} | {'yes' if idx in picks else 'no'} | "
                         f"{', '.join(map(str, c['broken']))} | {repair} |")
    (directory / "report.md").write_text("\n".join(lines)+"\n", encoding="utf-8")
    (directory / "migration.json").write_text(json.dumps(migration, indent=2)+"\n", encoding="utf-8")
    files = ["research.json", "prior-use.json", "migration.json", "DiscoveryReplay.lean", "report.md"]
    validation = dict(kernelChecked=["AssuranceLean.RequirementDiscovery", "Tests.RequirementDiscovery",
                                     "EvolutionReplay", "DiscoveryReplay"], profiles=profiles,
                      source=sha(evolution / "EvolutionReplay.lean"), sha256={f: sha(directory / f) for f in files})
    (directory / "validation.json").write_text(json.dumps(validation, indent=2)+"\n", encoding="utf-8")
    return profiles
