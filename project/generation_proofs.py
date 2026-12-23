"""Run the Lean generator against the verified inspection targets and certify each result."""
from pathlib import Path
import json
from discovery_proofs import grant
from knowledge_proofs import boolean, read, sha
from semantic_proofs import program
from store_proofs import number
from universal_proofs import query
from universal_repair_proofs import PROFILES

GENERATOR = """import DiscoveryReplay
import Tests.RequirementGeneration
open GuardReview ClaimExamples InspectReview Lean

-- Sensitivity controls. Changing just the program or just the contract
-- must change the output even though the other input remains fixed.
example : changes research (.sql reference) = [.joinCurrent, .wherePending, .preserve] := by
  decide +kernel
example : changes research (withoutSite .wherePending (.sql reference)) =
    [.joinCurrent, .preserve] := by decide +kernel
example : Assurance.RequirementGeneration.generate (sites (.sql reference)) base neighbors
    (fun i => contract research {i with same := true}) test =
    [.wherePending, .preserve] := by decide +kernel
example : Assurance.RequirementGeneration.generate (sites (.sql reference)) base neighbors
    (fun _ => true) test = [] := by decide +kernel

def describe (a : Claim) (f : Finding) :=
  let src := InspectReview.modify f.source f.patch
  Json.mkObj [("source", toJson f.id), ("sites", toJson (sites src)),
    ("requirements", toJson (changes a src))]

#eval IO.println (Json.mkObj [
  ("research", toJson (DiscoveryReplay.Research.findings.map (describe research))),
  ("prior-use", toJson (DiscoveryReplay.Prioruse.findings.map (describe priorUse)))]).compress
"""


def prepare(directory: Path, discovery: Path):
    v = read(discovery / "validation.json")
    if "DiscoveryReplay" not in v["kernelChecked"] or any(
            sha(discovery / f) != h for f, h in v["sha256"].items()):
        raise ValueError("changed discovery catalog")
    directory.mkdir(exist_ok=False)
    path = directory / "GenerateChanges.lean"
    path.write_text(GENERATOR, encoding="utf-8")
    return path


def extract(directory, discovery, lean, run, env):
    path = prepare(directory, discovery)
    proposals = json.loads(run(lean, path, env=env))
    (directory / "requirements.json").write_text(json.dumps(proposals, indent=2)+"\n", encoding="utf-8")


SITES = {"intact", "joinCurrent", "whereCurrent", "wherePending", "whereUnapproved",
         "whereUnspent", "preserve", "moved", "spent", "approved", "reopened"}
BACKUPS = {"revision", "pending", "receipt"}


def witness(w, claim):
    if (not w["accepted"] or w["finalPhase"] != "approved" or w["receipt"] != ["bob", w["issued"]]
            or w["phase"] not in ("pending", "reopened", "approved")):
        raise ValueError("not an unexpected approval")
    ops = {"bob.read": ".old (.ordinary (.read 1))", "alice.read": ".old (.ordinary (.read 0))",
           "alice.commit": ".old (.ordinary (.commit 0 true))", "reconsider": ".old (.reconsider 0)",
           "republish": f".old (.ordinary (.publish 0 (opening {claim})))",
           "withdraw": f".old (.ordinary (.publish 0 (DiscoveryReplay.lost {claim})))"}
    if w["grant"] is not None:
        ops["inspect"] = f".inspect {grant(w['grant'])} 1"
    path = ", ".join(ops[op] for op in w["path"])
    return (f"⟨[{path}], {number(w['issued'])}, {number(w['epoch'])}, "
            f".{w['phase']}, {boolean(w['spent'])}⟩")


def report(c, previous, claim):
    src = previous["programs"][c["id"]]["program"]
    code = ".sql " + query(src) if isinstance(src, list) else ".log " + program(src)
    if not set(c["patch"]) <= BACKUPS:
        raise ValueError("unrecognized patch")
    rows = []
    for r in c["checks"]:
        s, b, w = r["site"], r["backup"], r["witness"]
        if s not in SITES or (b is not None and b not in BACKUPS) or (b is None) != (w is None):
            raise ValueError("unrecognized requirement or missing evidence")
        evidence = f"some (.{b}, {witness(w, claim)})" if w else "none"
        rows.append(f"⟨.{s}, {evidence}⟩")
    patch = ", ".join("."+b for b in c["patch"])
    return f"⟨{number(c['id'])}, {code}, [{', '.join(rows)}], [{patch}]⟩"


def generate(directory: Path, discovery: Path):
    lines = ["import DiscoveryReplay", "import Tests.RequirementGeneration",
             "set_option warningAsError true", "set_option maxRecDepth 8192",
             "set_option maxHeartbeats 96000000", "open ClaimExamples UniversalReview GuardReview",
             "namespace GenerationReplay"]
    proofs = ["GuardReview.corresponds", "Assurance.RequirementGeneration.origin"]
    for name, label, _, claim in PROFILES:
        prior = "DiscoveryReplay."+label
        data = read(directory / (name+".json"))
        previous = read(discovery / (name+".json"))
        entries = [report(c, previous, claim) for c in data["programs"]]
        lines += ["namespace "+label,
                  "def ids : List Nat := [" + ", ".join(map(number, data["references"])) + "]",
                  "def reports : List Report := [\n  " + ",\n  ".join(entries) + "]",
                  f"theorem generated : GuardReview.coverage {prior}.findings ids reports = true ∧",
                  f"    ∀ r ∈ reports, correctReport {claim} r :=",
                  f"  GuardReview.batch {claim} {prior}.findings ids reports",
                  "    (by decide +kernel) (by decide +kernel)", "end "+label]
        proofs += [label+".generated", prior+".discovered"]
    lines += ["run_cmd Lean.Elab.Command.liftTermElabM do",
              "  for thm in [" + ", ".join("``"+p for p in proofs) + "] do",
              "    Assurance.Language.auditAxioms thm", "end GenerationReplay", ""]
    path = directory / "GenerationReplay.lean"
    path.write_text("\n".join(lines), encoding="utf-8")
    return path


def summarize(directory: Path, discovery: Path):
    summaries, migration = {}, {}
    proposals = read(directory / "requirements.json")
    lines = ["# Requirements generated from approval checks", "",
             "Each change asks for the original approval rule to survive omission of one named "
             "check. The combined repair covers each omission separately.", "",
             "[Lean proposals](requirements.json) · [Research](research.json) · "
             "[Prior commercial use](prior-use.json) · [Replacements](migration.json) · "
             "[Proof](GenerationReplay.lean) · [Hashes](validation.json)"]
    for name, *_ in PROFILES:
        data = read(directory / (name+".json"))
        prior = read(discovery / (name+".json"))
        cases = {c["id"]: c for c in data["programs"]}
        sources = {idx: [] for idx in cases}
        for item, prop, idx in zip(prior["cases"], proposals[name], data["references"], strict=True):
            if (item["id"] != prop["source"] or item["patch"]["target"] != idx or
                    prop["requirements"] != [r["site"] for r in cases[idx]["checks"][1:]]):
                raise ValueError("proposal or historical target mismatch")
            sources[idx].append(item["id"])
        rows = [r for c in cases.values() for r in c["checks"] if r["site"] != "intact"]
        failures = [r for r in rows if r["witness"]]
        costs = {n: sorted(i for i, c in cases.items() if len(c["patch"]) == n) for n in range(4)}
        required = {b: sum(r["backup"] == b for r in failures) for b in sorted(BACKUPS)}
        # Expectations are regression checks only. They are unavailable during synthesis.
        if (len(cases), len(rows), len(failures), len(costs[2]), len(costs[3]), required) != (
                62, 228, 179, 7, 55, {"revision": 62, "pending": 62, "receipt": 55}):
            raise ValueError("unexpected single-omission benchmark")
        summaries[name] = dict(programs=len(cases), requirements=len(rows), failures=len(failures),
                               alreadyMet=len(rows)-len(failures), required=required,
                               twoEdits=costs[2], threeEdits=costs[3], executions=data["executions"])
        migration[name] = {str(i): dict(sourceIds=sources[i], edits=c["patch"],
                                        replacement=c["replacement"]) for i, c in cases.items()}
        title = "Research" if name == "research" else "Prior commercial use"
        lines += ["", "## "+title, "",
                  f"{len(rows)} generated requirements across {len(cases)} programs. "
                  f"{len(failures)} fail and {len(rows)-len(failures)} already hold. "
                  f"The runtime executed {data['executions']} histories.", "",
                  "| Original check | Generated | Fail | Already hold | Backup needed on failure |",
                  "| --- | ---: | ---: | ---: | --- |"]
        for site in sorted({r["site"] for r in rows}):
            subset = [r for r in rows if r["site"] == site]
            bad = [r for r in subset if r["witness"]]
            edits = ", ".join(sorted({r["backup"] for r in bad})) or "none"
            lines.append(f"| {site} | {len(subset)} | {len(bad)} | {len(subset)-len(bad)} | {edits} |")
        lines += ["", "### Minimum combined repairs", "",
                  "Target IDs refer to the preceding inspection catalog. Source IDs show which "
                  "earlier programs converged on each target.", "",
                  "| Target | Source IDs | Checks whose omission breaks approval | Minimum backup set |",
                  "| ---: | --- | --- | --- |"]
        for idx, c in sorted(cases.items()):
            broken = ", ".join(r["site"] for r in c["checks"] if r["witness"])
            lines.append(f"| {idx} | {', '.join(map(str, sources[idx]))} | {broken} | "
                         f"{', '.join(c['patch'])} |")
    (directory / "report.md").write_text("\n".join(lines)+"\n", encoding="utf-8")
    (directory / "migration.json").write_text(json.dumps(migration, indent=2)+"\n", encoding="utf-8")
    files = ["research.json", "prior-use.json", "migration.json", "GenerateChanges.lean",
             "requirements.json", "GenerationReplay.lean", "report.md"]
    validation = dict(kernelChecked=["AssuranceLean.RequirementGeneration", "Tests.RequirementGeneration",
                                     "DiscoveryReplay", "GenerationReplay"], profiles=summaries,
                      source=sha(discovery / "DiscoveryReplay.lean"), sha256={f: sha(directory / f) for f in files})
    (directory / "validation.json").write_text(json.dumps(validation, indent=2)+"\n", encoding="utf-8")
    return summaries
