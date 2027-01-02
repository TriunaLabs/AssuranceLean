"""Replay the public research baseline and retain a log for each check."""
import argparse
import json
from pathlib import Path
import platform
import subprocess
import sys

PROJECT = Path(__file__).resolve().parent
ROOT = PROJECT.parent


def read(path):
    return json.loads(path.read_bytes())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="new directory for the replay evidence")
    output = parser.parse_args().output.resolve()
    output.mkdir(parents=True, exist_ok=False)
    python = [sys.executable, "-X", "utf8", "-B"]
    checks = [
        ("baseline", python + ["check_baseline.py"]),
        ("baseline-controls", python + ["test_baseline.py"]),
        ("gap-audit", python + ["check_audit.py"]),
        ("native", python + ["test.py", "--results", str(output / "native.json")]),
        ("language-example", ["lake", "env", "lean", "../docs/LanguageWalkthrough.lean"]),
        ("joint-requirements", ["lake", "env", "lean", "../docs/JointRequirements.lean"]),
        ("coverage", python + ["test_requirement_coverage.py", str(output / "coverage.json")]),
        ("adequacy", python + ["validate_adequacy.py", str(output / "adequacy.json")]),
        ("stategraph", python + ["validate_stategraph.py", str(output / "stategraph")]),
        ("revalidation", python + ["validate_revalidation.py", str(output / "revalidation")]),
        ("countermodels", python + ["validate_countermodels.py", str(output / "countermodels")]),
        ("selective", python + ["validate_selective.py", str(output / "selective"),
                                "--source", str(output / "countermodels")]),
        ("guarded", python + ["validate_guarded.py", str(output / "guarded"),
                              "--source", str(output / "countermodels"),
                              "--replay", str(ROOT / "evidence" / "guarded-staging.jsonl")]),
        ("enterprise", python + ["validate_enterprise.py", str(output / "enterprise"),
                                 "--source", str(output / "countermodels")]),
        ("codeguard", python + ["validate_codeguard.py", str(output / "codeguard"),
                                "--source", str(output / "countermodels")]),
        ("context", python + ["validate_context.py", str(output / "context"),
                              "--source", str(output / "countermodels")]),
        ("resolution", python + ["validate_resolution.py", str(output / "resolution")]),
        ("minimum-evidence", python + ["validate_minimum_evidence.py", str(output / "minimum-evidence")]),
        ("obligations", python + ["validate_obligations.py", str(output / "obligations")]),
        ("evidence-adequacy", python + ["validate_evidence_adequacy.py", str(output / "evidence-adequacy"),
                                        "--source", str(output / "obligations")]),
        ("gates", ["lake", "build", "case_history", "observe_signed_export", "refund_gate", "premise_review"]),
        *[("kernel-" + module, ["lake", "env", "leanchecker", "AssuranceRuntime." + module])
          for module in ("CaseHistory", "ExportProvenance", "Refunds", "OperationalPremises")],
        ("refunds", python + ["../examples/partial-refunds/validate.py", "--receipts", str(output / "refunds")]),
        ("receipts", python + ["runtime/test_refund_receipt.py"]),
        ("refund-adequacy", python + ["runtime/test_refund_adequacy.py", str(output)]),
        ("exports", python + ["runtime/test_signed_export.py"]),
        ("premises", python + ["runtime/demo_premises.py", str(output / "premises")]),
        ("composition", python + ["../examples/contract-composition/validate.py"]),
        ("history", python + ["runtime/demo_case_history.py", str(output / "history")]),
    ]
    results = {}
    summary = dict(system=platform.system(), python=platform.python_version(), checks=results)
    summary_file = output / "summary.json"

    def save():
        summary_file.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")

    for name, command in checks:
        print(f"Running {name}", flush=True)
        with (output / (name + ".log")).open("wb") as log:
            completed = subprocess.run(command, cwd=PROJECT, stdout=log, stderr=subprocess.STDOUT)
        results[name] = "PASS" if completed.returncode == 0 else "FAIL"
        save()
        if completed.returncode:
            raise SystemExit(f"{name} failed. See {output / (name + '.log')}")

    native = read(output / "native.json")
    same = read(output / "context" / "recovery.json") == read(ROOT / "evidence/recovery.json")
    results["publishedRecovery"] = "PASS" if same else "FAIL"
    if not same:
        save()
        raise SystemExit("Selective recovery replay differs from the published evidence")
    same = read(output / "context" / "broker.json") == read(ROOT / "evidence/broker.json")
    results["publishedBroker"] = "PASS" if same else "FAIL"
    if not same:
        save()
        raise SystemExit("Live context broker replay differs from the published evidence")
    same = read(output / "context" / "reuse.json") == read(ROOT / "evidence/reuse.json")
    results["publishedReuse"] = "PASS" if same else "FAIL"
    if not same:
        save()
        raise SystemExit("Context reuse replay differs from the published evidence")
    same = read(output / "context" / "correspondence.json") == read(ROOT / "evidence/correspondence.json")
    results["publishedCorrespondence"] = "PASS" if same else "FAIL"
    if not same:
        save()
        raise SystemExit("Correspondence replay differs from the published evidence")
    same = read(output / "context" / "completeness.json") == read(ROOT / "evidence/completeness.json")
    results["publishedCompleteness"] = "PASS" if same else "FAIL"
    if not same:
        save()
        raise SystemExit("Completeness replay differs from the published evidence")
    same = read(output / "codeguard" / "validation.json") == read(ROOT / "evidence/codeguard.json")
    results["publishedCodeGuard"] = "PASS" if same else "FAIL"
    if not same:
        save()
        raise SystemExit("CodeGuard replay differs from the published evidence")
    summary["nativeChecksPassed"] = sum(item["status"] == "PASS" for item in native)
    summary["calibration"] = read(output / "history" / "summary.json")
    matches = summary["calibration"] == read(ROOT / "evidence" / "case-history.json")
    results["publishedHistory"] = "PASS" if matches else "FAIL"
    save()
    if not matches:
        raise SystemExit("Calibration outcomes differ from evidence/case-history.json")
    print(summary_file)


if __name__ == "__main__":
    main()
