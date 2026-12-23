"""Search for unsupported approvals, recheck Lean modules and inspect exported traces."""
import argparse
import json
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from validate_adequacy import PROJECT, run
from concurrent_checks import check_schedules
from store_proofs import generate, summarize
import variant_proofs
import repair_proofs
import structural_proofs
import knowledge_proofs
import semantic_proofs
import universal_proofs
import requirement_proofs
import universal_repair_proofs
import selection_proofs
import evolution_proofs
import discovery_proofs
import generation_proofs
import combination_proofs


def supported(state, expected):
    snapshot = state["snapshot"]
    left = snapshot["evidence"]["left"]
    right = snapshot["evidence"]["right"]
    return bool(left and right and 16 <= snapshot["time"] < 20 and
                left["key"] == right["key"] and [left["value"], right["value"]] == expected)


def inspect(result):
    """Cross-check the observed before/after states independently of the Lean renderer."""
    expected = [term["expected"] for term in result["claim"]]
    paths = result["counterexamples"]
    if len(paths) != 20 or len({tuple(p["events"]) for p in paths}) != len(paths):
        raise ValueError("missing or duplicate counterexamples")
    if result["repairs"] != [["pending", "approved"]] or len(result["positive"]) != 2:
        raise ValueError("unexpected minimum or lost positive control")
    counts = {"pending": 0, "approved": 0}
    for path in paths:
        events, before = path["events"], path["baseline"]
        after, = path["repaired"]
        if len(events) != 5 or len(before) != 6 or len(after) != 6 or None in before:
            raise ValueError("invalid transition or incomplete trace")
        if before[-1]["phase"] != "approved" or supported(before[-1], expected):
            raise ValueError("claimed counterexample is not an unsupported approval")
        if any(s["phase"] == "approved" and not supported(s, expected) for s in before[:-1]):
            raise ValueError("earlier unsupported approval")
        if any(s and s["phase"] == "approved" and not supported(s, expected) for s in after):
            raise ValueError("repair failed")
        loss = next(i for i in range(1, len(before))
                    if supported(before[i-1], expected) and not supported(before[i], expected))
        phase = before[loss - 1]["phase"]
        if after[:loss] != before[:loss] or after[loss]["phase"] != "reopened":
            raise ValueError("wrong reopening boundary")
        if (phase == "pending" and after[-1] is not None) or (
                phase == "approved" and after[-1]["phase"] != "reopened"):
            raise ValueError("stale ticket or missed reopening")
        path["lossDuring"] = phase
        path["cause"] = events[loss - 1]
        counts[phase] += 1
    return counts


def render(data):
    lines = ["# Temporal specification adequacy", "",
             "These are synthetic workflows. The baseline validates evidence when preparing a review. "
             "Each row is a shortest valid history that ends with an unsupported approval. "
             "The repaired workflow cancels a pending ticket or reopens an existing approval on loss of support.", ""]
    for name, result in data.items():
        left, right = result["sources"]
        title = {"research": "Research", "prior-use": "Prior commercial use"}[name]
        lines += [f"## {title}", "",
                  f"The first record is **{left['name']}**. The second is **{right['name']}**. "
                  f"Reassignment moves the second record to a different {left['keySpace']}.", "",
                  f"Valid histories at depths 0–5 had counts {result['validByDepth']}. "
                  "The unique minimum watches pending and approved reviews.", "",
                  "| Operations in order | Support lost during | Repaired outcome |", "| --- | --- | --- |"]
        for path in result["counterexamples"]:
            sequence = " → ".join(path["events"])
            phase = path["lossDuring"]
            outcome = "Ticket cancelled, approval disabled" if phase == "pending" else "Approval reopened"
            lines.append(f"| {sequence} | {phase} | {outcome} |")
        lines.append("")
    lines += ["Lean checked all shortest failures and proved safety for every finite history of the "
              "repaired models. The proof assumes the declared operations and input meanings. "
              "It does not certify a deployed service.", "", "[All states](report.json) · [Validation](validation.json)", ""]
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="fresh output directory")
    output = parser.parse_args().output.resolve()
    output.mkdir(parents=True, exist_ok=False)
    run("lake", "build", "+AssuranceLean.Concurrent", "+AssuranceLean.EvidenceCandidates",
        "+AssuranceLean.CheckCombinations", "revalidate")
    prefix = Path(run("lake", "env", "lean", "--print-prefix"))
    lean = prefix / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    checker = lean.with_name("leanchecker" + lean.suffix)
    checked = []
    exports = {}
    with TemporaryDirectory() as folder:
        root = Path(folder)
        (root / "Tests").mkdir()
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([folder, str(PROJECT / ".lake/build/lib/lean")]))
        for module in ["AssuranceLean.StateGraph", "AssuranceLean.Concurrent", "Tests.EvidenceAdequacy",
                       "Tests.TemporalAdequacy", "Tests.ConcurrentAdequacy", "Tests.StoreConformance",
                       "Tests.TransactionAlternatives", "Tests.TransactionRepairs", "Tests.StructuralRepairs",
                       "AssuranceLean.Knowledge", "AssuranceLean.Transfer", "Tests.KnowledgeTransfer",
                       "AssuranceLean.SemanticTransfer", "Tests.SemanticTransfer",
                       "AssuranceLean.UniversalTransfer", "Tests.UniversalTransfer",
                       "AssuranceLean.RequirementCorrectness", "Tests.RequirementCorrectness",
                       "AssuranceLean.UniversalRepair", "Tests.UniversalRepair",
                       "AssuranceLean.RepairSelection", "Tests.RepairSelection",
                       "AssuranceLean.RequirementEvolution", "Tests.RequirementEvolution",
                       "AssuranceLean.RequirementDiscovery", "Tests.RequirementDiscovery",
                       "AssuranceLean.RequirementGeneration", "Tests.RequirementGeneration",
                       "AssuranceLean.CheckCombinations", "Tests.CheckCombinations"]:
            print("Checking", module, flush=True)
            if module.startswith("Tests."):
                path = Path(*module.split("."))
                stdout = run(lean, "-o", root / path.with_suffix(".olean"),
                             path.with_suffix(".lean"), env=env)
                if stdout:
                    exports[module] = json.loads(stdout)
            run(checker, module, env=env)
            checked.append(module)
        data = exports["Tests.TemporalAdequacy"]
        if set(data) != {"research", "prior-use"}:
            raise ValueError("missing profile")
        counts = {name: inspect(result) for name, result in data.items()}
        concurrent = check_schedules(exports["Tests.ConcurrentAdequacy"], output)
        store = output / "sqlite"
        print("Running SQLite workers", flush=True)
        print(run(sys.executable, "-X", "utf8", "-B", "runtime/test_transactional_review.py",
                  output / "concurrent.json", store), flush=True)
        replay = generate(store)
        print("Checking committed SQLite histories", flush=True)
        run(lean, "-R", store, "-o", root / "StoreReplay.olean", replay, env=env)
        run(checker, "StoreReplay", env=env)
        checked.append("StoreReplay")
        stats = summarize(store)
        variants = output / "variants"
        work = output / "variant-work.json"
        work.write_text(json.dumps(exports["Tests.TransactionAlternatives"]), encoding="utf-8")
        print("Running generated SQLite implementations", flush=True)
        print(run(sys.executable, "-X", "utf8", "-B", "runtime/test_transaction_variants.py",
                  work, variants), flush=True)
        work.replace(variants / "work.json")
        replay = variant_proofs.generate(variants, store / "observations.json")
        print("Checking first defects and minimum diagnostic schedules", flush=True)
        run(lean, "-R", variants, "-o", root / "VariantReplay.olean", replay, env=env)
        run(checker, "VariantReplay", env=env)
        checked.append("VariantReplay")
        alternatives = variant_proofs.summarize(variants)
        repairs = output / "repairs"
        print("Synthesizing minimum repairs and running fresh SQLite transactions", flush=True)
        print(run(sys.executable, "-X", "utf8", "-B", "runtime/test_transaction_repairs.py",
                  variants, repairs), flush=True)
        replay = repair_proofs.generate(repairs)
        print("Checking minimality, ties, counterexamples and repaired executions", flush=True)
        run(lean, "-R", repairs, "-o", root / "RepairReplay.olean", replay, env=env)
        run(checker, "RepairReplay", env=env)
        checked.append("RepairReplay")
        repaired = repair_proofs.summarize(repairs, variants)
        structural = output / "structural"
        for name in ("research", "prior-use"):
            print("Deriving SQL edits from counterexamples for", name, flush=True)
            log = run(sys.executable, "-X", "utf8", "-B", "runtime/test_structural_repairs.py",
                      variants, structural, "--profile", name)
            print("\n".join(line for line in log.splitlines() if line.startswith(name)), flush=True)
        replay = structural_proofs.generate(structural)
        print("Checking structural edit subsets, rejected prefixes and fresh executions", flush=True)
        run(lean, "-R", structural, "-o", root / "StructuralReplay.olean", replay, env=env)
        run(checker, "StructuralReplay", env=env)
        checked.append("StructuralReplay")
        derived = structural_proofs.summarize(structural, variants)
        knowledge = output / "knowledge"
        print("Discovering transfers and revalidating their dependencies", flush=True)
        print(run(sys.executable, "-X", "utf8", "-B", "runtime/test_knowledge.py",
                  structural, knowledge), flush=True)
        replay = knowledge_proofs.generate(knowledge)
        run(lean, "-R", knowledge, "-o", root / "KnowledgeReplay.olean", replay, env=env)
        run(checker, "KnowledgeReplay", env=env)
        checked.append("KnowledgeReplay")
        transfers = knowledge_proofs.summarize(knowledge, structural)
        print(run(sys.executable, "-X", "utf8", "-B", "runtime/test_knowledge.py",
                  structural, knowledge, "--check-release"), flush=True)
        semantic = output / "semantic"
        print("Measuring SQL behavior and replaying event streams", flush=True)
        run(sys.executable, "-X", "utf8", "-B", "runtime/test_semantic_transfer.py", knowledge, semantic)
        replay = semantic_proofs.generate(semantic)
        run(lean, "-R", semantic, "-o", root / "SemanticReplay.olean", replay, env=env)
        run(checker, "SemanticReplay", env=env)
        checked.append("SemanticReplay")
        behavior = semantic_proofs.summarize(semantic, knowledge)
        print(run(sys.executable, "-X", "utf8", "-B", "runtime/test_semantic_transfer.py",
                  knowledge, semantic, "--check-release"), flush=True)
        universal = output / "universal"
        print("Proving equivalence over arbitrary finite histories and checking counterexamples", flush=True)
        print(run(sys.executable, "-X", "utf8", "-B", "runtime/test_universal_transfer.py", universal),
              flush=True)
        replay = universal_proofs.generate(universal, semantic)
        run(lean, "-R", universal, "-o", root / "UniversalReplay.olean", replay, env=env)
        run(checker, "UniversalReplay", env=env)
        checked.append("UniversalReplay")
        equivalence = universal_proofs.summarize(universal, semantic)
        requirements = output / "requirements"
        print("Searching for contract violations and proving all remaining implementations", flush=True)
        print(run(sys.executable, "-X", "utf8", "-B", "runtime/test_requirement_correctness.py",
                  semantic, requirements), flush=True)
        replay = requirement_proofs.generate(requirements, universal, semantic)
        run(lean, "-R", requirements, "-o", root / "RequirementReplay.olean", replay, env=env)
        run(checker, "RequirementReplay", env=env)
        checked.append("RequirementReplay")
        correctness = requirement_proofs.summarize(requirements, universal)
        synthesis = output / "universal-repairs"
        print("Synthesizing minimum universal repairs and checking all ties", flush=True)
        print(run(sys.executable, "-X", "utf8", "-B", "runtime/test_universal_repairs.py",
                  semantic, requirements, synthesis), flush=True)
        replay = universal_repair_proofs.generate(synthesis, requirements)
        run(lean, "-R", synthesis, "-o", root / "UniversalRepairReplay.olean", replay, env=env)
        run(checker, "UniversalRepairReplay", env=env)
        checked.append("UniversalRepairReplay")
        minimum_repairs = universal_repair_proofs.summarize(synthesis, requirements)
        selection = output / "repair-selection"
        print("Ranking tied minimum repairs and replaying selected programs", flush=True)
        replay = selection_proofs.generate(selection, synthesis)
        print(run(sys.executable, "-X", "utf8", "-B", "runtime/test_repair_selection.py",
                  synthesis, selection), flush=True)
        run(lean, "-R", selection, "-o", root / "SelectionReplay.olean", replay, env=env)
        run(checker, "SelectionReplay", env=env)
        checked.append("SelectionReplay")
        selected = selection_proofs.summarize(selection, synthesis)
        evolution = output / "requirement-evolution"
        print("Revalidating historical programs under reconsideration and proving minimum repairs", flush=True)
        print(run(sys.executable, "-X", "utf8", "-B", "runtime/test_requirement_evolution.py",
                  synthesis, selection, evolution), flush=True)
        replay = evolution_proofs.generate(evolution, selection)
        run(lean, "-R", evolution, "-o", root / "EvolutionReplay.olean", replay, env=env)
        run(checker, "EvolutionReplay", env=env)
        checked.append("EvolutionReplay")
        evolved = evolution_proofs.summarize(evolution, selection)
        discovery = output / "requirement-discovery"
        print("Searching for inspection permissions that break verified reviews", flush=True)
        print(run(sys.executable, "-X", "utf8", "-B", "runtime/test_requirement_discovery.py",
                  evolution, discovery), flush=True)
        replay = discovery_proofs.generate(discovery, evolution)
        run(lean, "-R", discovery, "-o", root / "DiscoveryReplay.olean", replay, env=env, timeout=900)
        run(checker, "DiscoveryReplay", env=env, timeout=900)
        checked.append("DiscoveryReplay")
        discovered = discovery_proofs.summarize(discovery, evolution)
        generation = output / "requirement-generation"
        print("Generating single-check resilience requirements from verified programs", flush=True)
        generation_proofs.extract(generation, discovery, lean, run, env)
        print(run(sys.executable, "-X", "utf8", "-B", "runtime/test_requirement_generation.py",
                  discovery, generation), flush=True)
        replay = generation_proofs.generate(generation, discovery)
        run(lean, "-R", generation, "-o", root / "GenerationReplay.olean", replay, env=env, timeout=900)
        run(checker, "GenerationReplay", env=env, timeout=900)
        checked.append("GenerationReplay")
        generated = generation_proofs.summarize(generation, discovery)
        combinations = output / "check-combinations"
        print("Checking simultaneous losses of original and backup checks", flush=True)
        print(run(sys.executable, "-X", "utf8", "-B", "runtime/test_check_combinations.py",
                  discovery, generation, combinations), flush=True)
        replay = combination_proofs.generate(combinations, generation)
        matrix = json.loads(run(lean, "-R", combinations, "-o", root / "CombinationReplay.olean",
                                replay, env=env, timeout=900))
        run(checker, "CombinationReplay", env=env, timeout=900)
        checked.append("CombinationReplay")
        combined = combination_proofs.summarize(combinations, generation, matrix)
    validation = dict(toolchain=(PROJECT / "lean-toolchain").read_text().strip(),
                      kernelChecked=checked, shortestFailures=counts, concurrent=concurrent,
                      sqlite=stats, alternatives=alternatives, repairs=repaired, structural=derived,
                      transfers=transfers, semantic=behavior, universal=equivalence, requirements=correctness,
                      universalRepairs=minimum_repairs, repairSelection=selected, requirementEvolution=evolved,
                      requirementDiscovery=discovered, requirementGeneration=generated, checkCombinations=combined)
    for filename, value in [("report.json", data), ("validation.json", validation)]:
        (output / filename).write_text(json.dumps(value, indent=2) + "\n", encoding="utf-8")
    (output / "report.md").write_text(render(data), encoding="utf-8")
    print(counts)
    print(concurrent)
    print(stats)
    print(alternatives)
    print(repaired)
    print(derived)
    print(transfers)
    print(behavior)
    print(equivalence)
    print(correctness)
    print(minimum_repairs)
    print(selected)
    print(evolved)
    print(discovered)
    print(generated)
    print(combined)
    print(combinations / "report.md")
    print(generation / "report.md")
    print(discovery / "report.md")
    print(evolution / "report.md")
    print(selection / "report.md")
    print(synthesis / "report.md")
    print(requirements / "report.md")
    print(universal / "report.md")
    print(semantic / "report.md")
    print(knowledge / "report.md")
    print(structural / "report.md")
    print(repairs / "report.md")
    print(variants / "report.md")
    print(store / "report.md")
    print(output / "concurrent.md")
    print(output / "report.md")


if __name__ == "__main__":
    main()
