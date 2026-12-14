"""Inspect checked requirement links and declared effects in Lean modules."""
import argparse
from copy import deepcopy
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

PROJECT = Path(__file__).resolve().parent
EXAMPLES = [PROJECT.parent / "docs" / (name + ".lean")
            for name in ("LanguageWalkthrough", "JointRequirements", "LLMToolContract")]


def inventory(sources):
    """Compile the supplied examples, then query their combined imported Lean environment."""
    with TemporaryDirectory() as directory:
        # Lake prepends its build directory. Put newly compiled modules ahead of older namesakes.
        probe = "import json, os, shutil; print(json.dumps([shutil.which('lean'), os.environ['LEAN_PATH']]))"
        lean, paths = json.loads(subprocess.check_output(
            ["lake", "env", sys.executable, "-c", probe], cwd=PROJECT, encoding="utf-8"))
        if not lean:
            raise OSError("Lean executable missing from the Lake environment")
        env = dict(os.environ, LEAN_PATH=directory + os.pathsep + paths)
        imports = ["import AssuranceLean.Coverage"]
        for source in sources:
            source = source.resolve(strict=True)
            name = source.stem
            if source.suffix != ".lean" or not name.isidentifier() or f"import {name}" in imports:
                raise ValueError(f"expected a distinct Lean module filename: {source}")
            target = Path(directory) / (name + ".olean")
            run = subprocess.run([lean, "-R", source.parent, "-o", target, source],
                                 cwd=PROJECT, env=env, capture_output=True, encoding="utf-8")
            if run.returncode:
                raise ValueError(run.stdout + run.stderr)
            imports.append(f"import {name}")
        run = subprocess.run([lean, "--stdin"], cwd=PROJECT, env=env,
                             input="\n".join(imports + ["#assurance_coverage", ""]),
                             capture_output=True, encoding="utf-8")
        if run.returncode:
            raise ValueError(run.stdout + run.stderr)
        return json.loads(run.stdout)


def review(data, expected, expected_effects=()):
    """A revision label has no ordering. Only an explicit target makes a proof stale."""
    data = {k: deepcopy(data[k]) for k in ("requirements", "sets", "assessments", "contracts", "links")}
    requirements = {r["name"]: r for r in data["requirements"]}
    contracts = {c["name"]: c for c in data["contracts"]}
    sets = {s["name"]: s for s in data["sets"]}
    revisions = {}
    for r in requirements.values():
        key = (r["id"], r["revision"])
        if key in revisions:
            raise ValueError(f"ambiguous revision {key}: {revisions[key]} and {r['name']}")
        revisions[key] = r["name"]
        r["evidence"] = []
        r["sets"] = []
    for key in expected.items():
        if key not in revisions:
            raise ValueError(f"unknown expected revision: {key}")
    for c in contracts.values():
        c["requirements"] = []
    for link in data["links"]:
        name = link["requirement"]
        contracts[link["contract"]]["requirements"].append(name)
        requirements[name]["evidence"].append(dict(contract=link["contract"], proof=link["proof"]))
    for s in sets.values():
        for name in s["members"]:
            requirements[name]["sets"].append(s["name"])
    for a in data["assessments"]:
        s = sets[a["set"]]
        proofs = a["proofs"]
        conflict = s["proofs"]["MinimalConflict"] or s["proofs"]["Conflict"] or proofs["ConflictAt"]
        a["conflictProof"] = conflict
        if proofs["Meets"]:
            a["status"] = "meets"
            for name in s["members"]:
                requirements[name]["evidence"].append(dict(assessment=a["name"], proof=proofs["Meets"]))
        elif conflict:
            a["status"] = "conflict"
        elif proofs["Fails"]:
            a["status"] = "fails"
        else:
            a["status"] = "unresolved"

    for r in requirements.values():
        r["status"] = "covered" if r["evidence"] else "unproved"
        r["otherProvedRevisions"] = sorted(other["revision"] for other in requirements.values()
                                           if other["id"] == r["id"] and other is not r and other["evidence"])
    stale = []
    for r in requirements.values():
        if r["id"] in expected and expected[r["id"]] != r["revision"] and r["evidence"]:
            stale.append(dict(requirement=r["name"], id=r["id"], revision=r["revision"],
                              expected=expected[r["id"]], evidence=r["evidence"]))
    for c in contracts.values():
        links = [requirements[n] for n in c["requirements"]]
        if not c["proof"] or any(not o["proof"] for o in c["obligations"]):
            c["status"] = "open"
        elif not links:
            c["status"] = "unlinked"
        elif any(r["revision"] != expected.get(r["id"], r["revision"]) for r in links):
            c["status"] = "stale"
        else:
            c["status"] = "covered"
    effects = {c["name"] for c in contracts.values() if c["family"] == "Assurance.EffectProgram"}
    missing_effects = set(expected_effects) - effects
    gaps = {
        "unproved": sorted(r["name"] for r in requirements.values() if not r["evidence"]),
        "staleLinks": sorted(stale, key=lambda r: r["requirement"]),
        "missingEffects": sorted(missing_effects),
        "uncoveredEffects": sorted(name for name in effects if contracts[name]["status"] != "covered"),
        "openContracts": sorted(c["name"] for c in contracts.values() if c["status"] == "open"),
        "unlinkedContracts": sorted(c["name"] for c in contracts.values() if not c["requirements"]),
        "unassessedSets": sorted(set(sets) - {a["set"] for a in data["assessments"]}),
        "unmetAssessments": sorted(a["name"] for a in data["assessments"] if a["status"] != "meets"),
    }
    return dict(schema="assurance.coverage/1", expected=expected,
                expectedEffects=sorted(set(expected_effects)), gaps=gaps, **data)


def display(report):
    covered = sum(r["status"] == "covered" for r in report["requirements"])
    print(f"{covered} of {len(report['requirements'])} requirement revisions have implementation proofs")
    for r in report["requirements"]:
        evidence = ", ".join(e["proof"] for e in r["evidence"])
        if not evidence and r["otherProvedRevisions"]:
            evidence = "proof exists for revision " + ", ".join(r["otherProvedRevisions"])
        print(f"{r['id']}@{r['revision']}  {r['status']}  {evidence}".rstrip())
    for s in report["gaps"]["staleLinks"]:
        print(f"STALE  {s['id']}@{s['revision']}  expected {s['expected']}")
    for a in report["assessments"]:
        print(f"{a['name']}  {a['status']}  {a['implementation']['expression']}")
    for c in report["contracts"]:
        print(f"{c['name']}  {c['status']}  {c['implementation']['expression']}")
    for name in report["gaps"]["missingEffects"]:
        print(f"MISSING EFFECT  {name}")
    for name in report["gaps"]["unassessedSets"]:
        print(f"UNASSESSED SET  {name}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sources", type=Path, nargs="*", default=EXAMPLES)
    parser.add_argument("--output", type=Path, help="new JSON report file")
    parser.add_argument("--expect", action="append", default=[], metavar="ID@REVISION")
    parser.add_argument("--expect-effect", action="append", default=[], metavar="CONTRACT",
                        help="fully qualified name of an effect contract expected in this scope")
    parser.add_argument("--strict", action="store_true", help="exit 1 on any reported gap")
    args = parser.parse_args()
    expected = {}
    for pin in args.expect:
        key, _, rev = pin.rpartition("@")
        if not key or not rev or key in expected:
            parser.error(f"expected one ID@REVISION per ID, got {pin}")
        expected[key] = rev
    try:
        report = review(inventory(args.sources), expected, args.expect_effect)
        if args.output:
            with args.output.open("x", encoding="utf-8", newline="\n") as f:
                json.dump(report, f, indent=2, sort_keys=True)
                f.write("\n")
        display(report)
        return int(args.strict and (not report["requirements"] or any(report["gaps"].values())))
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as error:
        print(error, file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
