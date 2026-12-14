"""Exercise the public CLI and check the preview's imported declarations and intentional gaps."""
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from requirement_coverage import PROJECT, review


def check(condition, message):
    if not condition:
        raise ValueError(message)


def report(path, *args, expect_exit=0, env=None):
    run = subprocess.run([sys.executable, "-B", "requirement_coverage.py", "--output", path, *args],
                         cwd=PROJECT, env=env)
    check(run.returncode == expect_exit, f"unexpected coverage exit {run.returncode}")
    return json.loads(path.read_bytes())


def main(output):
    data = report(output.resolve(), "--expect", "REQ-PAY-014@2-proposed", "--expect", "CALIBRATION@2",
                  "--strict", expect_exit=1)
    gaps = data["gaps"]
    check(gaps["unproved"] == ["JointRequirements.CalibrationV2", "LanguageWalkthrough.StrictRefundLimit"],
          "revision coverage leaked across statements")
    check({(r["id"], r["revision"], r["expected"]) for r in gaps["staleLinks"]} ==
          {("REQ-PAY-014", "1", "2-proposed"), ("CALIBRATION", "1", "2")}, "stale proof targets")
    check(gaps["uncoveredEffects"] == ["LLMToolContract.Outbound"], "unlinked effect missing")
    cases = {a["name"]: a for a in data["assessments"]}
    check({n: a["status"] for n, a in cases.items()} == {
        "JointRequirements.Original": "meets", "JointRequirements.Refusal": "fails",
        "JointRequirements.Revised": "conflict"}, "assessment outcomes conflated")
    check(cases["JointRequirements.Original"]["implementation"]["dependencies"] ==
          ["JointRequirements.allocate"], "allocator dependency missing")
    requirements = {r["name"]: r for r in data["requirements"]}
    check(len(requirements) == 6, "expected all imported declarations, including the current allocator")
    for member in ("Inspection", "CalibrationV1", "Budget"):
        check(requirements["JointRequirements." + member]["evidence"] == [
            dict(assessment="JointRequirements.Original", proof="JointRequirements.Original.Meets.checked")],
            "wrong joint proof attribution")
    cap = next(c for c in data["contracts"] if c["name"] == "LanguageWalkthrough.RefundCap")
    check(cap["requirements"] == ["LanguageWalkthrough.RefundLimitV1"] and
          cap["implementation"]["dependencies"] == ["AssuranceRuntime.Refunds.post"] and
          cap["status"] == "stale", "wrong refund trace")
    with TemporaryDirectory() as tmp:
        # An older installed module of the same name must never shadow the selected source.
        (Path(tmp) / "CoverageControls.olean").write_bytes(b"stale module")
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(filter(None, [tmp, os.getenv("LEAN_PATH")])))
        positive = report(Path(tmp) / "delivery.json", "Tests/CoverageControls.lean",
                          "--strict", "--expect-effect", "CoverageControls.Delivery", env=env)
        check(not any(positive["gaps"].values()), "fully covered contract reported gaps")
        missing = review(positive, {}, ["Missing.Send"])
        check(missing["gaps"]["missingEffects"] == ["Missing.Send"], "undeclared effect disappeared")
        check(not missing["gaps"]["staleLinks"], "unrequested revision comparison")
        positive["requirements"].append(dict(positive["requirements"][0], name="Another.Delivery"))
        try:
            review(positive, {})
        except ValueError as exc:
            check("ambiguous revision" in str(exc), "wrong duplicate error")
        else:
            raise ValueError("duplicate requirement revision accepted")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
