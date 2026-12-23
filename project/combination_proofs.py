"""Certify the observed minimal losses and cross-check every restoration set."""
from collections import Counter
import json
from pathlib import Path

from generation_proofs import SITES, BACKUPS, witness
from knowledge_proofs import read, sha
from store_proofs import number
from universal_repair_proofs import PROFILES

MODES = ("original", "reinforced")
ROLES = ("revision", "pending", "receipt")


def locations(labels):
    terms = []
    for label in labels:
        if label in SITES - {"intact"}:
            terms.append(".original ."+label)
        elif label.startswith("backup.") and label[7:] in BACKUPS:
            terms.append(".backup ."+label[7:])
        else:
            raise ValueError("unknown check location")
    return "["+", ".join(terms)+"]"


def family(group, traces):
    cuts = {}
    for case in group["cuts"]:
        w = case["witness"]
        failed = [b for b, flag in zip(ROLES, (w["issued"] != w["epoch"], w["phase"] != "pending",
                                               w["spent"]), strict=True) if flag]
        if len(failed) != 1 or failed[0] in cuts:
            raise ValueError("ambiguous failure or duplicate cut")
        key = failed[0]
        if traces.setdefault(key, w) != w:
            raise ValueError("inconsistent witness for the same obligation")
        cuts[key] = locations(case["missing"])
    return "⟨"+locations(group["sites"])+", ["+", ".join(cuts[b] for b in ROLES)+"]⟩"


def generate(directory: Path, generation: Path):
    v = read(generation / "validation.json")
    if "GenerationReplay" not in v["kernelChecked"] or any(
            sha(generation/f) != h for f, h in v["sha256"].items()):
        raise ValueError("changed single-check evidence")
    lines = ["import GenerationReplay", "import Tests.CheckCombinations",
             "set_option warningAsError true", "set_option maxRecDepth 8192",
             "set_option maxHeartbeats 48000000", "open CombinedReview ClaimExamples UniversalReview",
             "namespace CombinationReplay"]
    proofs = ["CombinedReview.options_iff", "CombinedReview.subsets_iff"]
    exports = []
    for name, label, _, claim in PROFILES:
        data = read(directory/(name+".json"))
        prior = "GenerationReplay."+label+".reports"
        traces, entries = {}, []
        for p in data["programs"]:
            groups = [family(p[m], traces) for m in MODES]
            entries.append(f"⟨{number(p['id'])}, {groups[0]}, {groups[1]}⟩")
        lines += ["namespace "+label, "def traces : GuardReview.Backup → GuardReview.Witness"] + [
            "  | ."+b+" => "+witness(traces[b], claim) for b in ROLES]
        lines += ["def results : List (Nat × Family × Family) := [\n  "+",\n  ".join(entries)+"]",
                  (f"theorem verified : {prior}.length = results.length ∧ ∀ p ∈ {prior}.zip results,\n"
                     "    p.2 = (p.1.id, describe (catalog p.1.src []), describe (catalog p.1.src p.1.patch)) ∧\n"
                     f"    Certified {claim} p.1.src [] ∧ Certified {claim} p.1.src p.1.patch :=\n"
                     f"  CombinedReview.batch {claim} traces {prior} results\n"
                     "    (by decide +kernel) (by decide +kernel) (by decide +kernel)"), "end "+label]
        proofs += [label+".verified", "GenerationReplay."+label+".generated"]
        exports.append(f'("{name}", Lean.toJson ({prior}.map fun r => '
                       '[enumerate (catalog r.src []), enumerate (catalog r.src r.patch)]))')
    lines += ["run_cmd Lean.Elab.Command.liftTermElabM do",
              "  for thm in ["+", ".join("``"+p for p in proofs)+"] do",
              "    Assurance.Language.auditAxioms thm",
              "#eval IO.println (Lean.Json.mkObj ["+",\n  ".join(exports)+"]).compress",
              "end CombinationReplay", ""]
    path = directory/"CombinationReplay.lean"
    path.write_text("\n".join(lines), encoding="utf-8")
    return path


def compare(group, lean):
    """Executable Lean uses catalog indices, the store search uses check names."""
    labels = group["sites"]
    def indices(xs):
        return tuple(labels.index(x) for x in xs)
    actual = {indices(c["missing"]): (c["cost"], sorted(indices(p) for p in c["repairs"]))
              for c in group["cases"]}
    expected = {tuple(m): (n, sorted(map(tuple, options))) for m, (n, options) in lean}
    if (len(actual) != len(group["cases"]) or len(expected) != len(lean) or
            len(actual) != 2**len(labels) or actual != expected or
            any(c["failed"] != bool(c["cost"]) for c in group["cases"])):
        raise ValueError("store and Lean combination or minimum restoration mismatch")
    return len(actual)


def summarize(directory, generation, exported):
    results = {}
    lines = ["# Which checks must disappear together?", "",
             "A minimal failure means every proper subset passes. Each repair restores a missing "
             "check at unit cost. Original and reinforced results describe two versions of the "
             "same programs. Counts include one intact control per target.", "",
             "[Research](research.json) · [Prior commercial use](prior-use.json) · "
             "[Proof](CombinationReplay.lean) · [Hashes](validation.json)"]
    for name, *_ in PROFILES:
        data = read(directory/(name+".json"))
        xs = data["programs"]
        if data["profile"] != name or len(xs) != 62:
            raise ValueError("unexpected program catalog")
        title = "Research" if name == "research" else "Prior commercial use"
        results[name] = dict(executions=data["executions"])
        lines += ["", "## "+title, "",
                  "| Version | Cases | Fail | Minimal singles | Minimal pairs | Restore 1 | Restore 2 | Restore 3 |",
                  "| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |"]
        for i, mode in enumerate(MODES):
            count = sum(compare(p[mode], out[i]) for p, out in zip(xs, exported[name], strict=True))
            failures = [c for p in xs for c in p[mode]["cases"] if c["failed"]]
            cuts = [c for p in xs for c in p[mode]["cuts"]]
            sizes = Counter(len(c["missing"]) for c in cuts)
            costs = Counter(c["cost"] for c in failures)
            expected = ((848, {1: 179, 2: 7}, {1: 327, 2: 309, 3: 97}) if mode == "original"
                        else (6208, {2: 186}, {1: 2619, 2: 873, 3: 97}))
            if (count, sizes, costs) != expected:
                raise ValueError("combination regression")
            results[name][mode] = dict(cases=count, failures=len(failures),
                                       minimalBySize={str(n): sizes[n] for n in sorted(sizes)},
                                       repairCosts={str(n): costs[n] for n in sorted(costs)})
            lines.append(f"| {mode} | {count} | {len(failures)} | {sizes[1]} | {sizes[2]} | "
                         f"{costs[1]} | {costs[2]} | {costs[3]} |")
        lines += ["", "### Minimal pairs after reinforcement", "",
                  "Restore either check in a pair. If several pairs fail, restore one from each. "
                  "Target IDs come from the previous inspection catalog.", "",
                  "| Missing together | Programs | Target IDs |", "| --- | ---: | --- |"]
        pairs = {}
        for p in xs:
            for cut in p["reinforced"]["cuts"]:
                pairs.setdefault(tuple(cut["missing"]), []).append(p["id"])
        for pair, ids in sorted(pairs.items()):
            lines.append(f"| {' + '.join(pair)} | {len(ids)} | {', '.join(map(str, ids))} |")
        lines += ["", "### All minimum choices for a multi-condition failure", ""]
        example = xs[0]
        loss = max(example["reinforced"]["cases"], key=lambda c: c["cost"])
        lines += [f"Target {example['id']} loses {', '.join(loss['missing'])}. "
                  f"Each of these {len(loss['repairs'])} repairs restores {loss['cost']} checks.", ""]
        lines += ["- "+", ".join(es) for es in loss["repairs"]]
    (directory/"report.md").write_text("\n".join(lines)+"\n", encoding="utf-8")
    files = ["research.json", "prior-use.json", "CombinationReplay.lean", "report.md"]
    validation = dict(kernelChecked=["AssuranceLean.CheckCombinations", "Tests.CheckCombinations",
                                     "GenerationReplay", "CombinationReplay"], profiles=results,
                      source=sha(generation/"GenerationReplay.lean"), sha256={f: sha(directory/f) for f in files})
    (directory/"validation.json").write_text(json.dumps(validation, indent=2)+"\n", encoding="utf-8")
    return results
