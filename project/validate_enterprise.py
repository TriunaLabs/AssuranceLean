"""Kernel-replay enterprise contracts, then run the offline Rust and infrastructure controls."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from validate_adequacy import PROJECT, run


def check_baseline():
    basis = json.loads((PROJECT / "enterprise-baseline.json").read_bytes())
    if basis["schema"] != "enterprise-baseline/1" or not basis["sources"]:
        raise SystemExit("invalid enterprise baseline")
    for name, expected in basis["sources"].items():
        source = (PROJECT / name).resolve()
        if not source.is_relative_to(PROJECT) or hashlib.sha256(source.read_bytes()).hexdigest() != expected:
            raise SystemExit(f"enterprise baseline changed, review required for {name}")
    return basis["profiles"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--source", type=Path, required=True, help="fresh AL-02 evidence")
    args = parser.parse_args()
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=False)
    expected = check_baseline()
    run("lake", "build", "enterprise_check", "guarded_review", "argument_review", "+AssuranceLean.Language")
    prefix = Path(run("lake", "env", "lean", "--print-prefix"))
    lean = prefix / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    modules = ["AssuranceLib.Enterprise", "AssuranceLean.Rust", "Tests.EnterpriseControls"]
    with TemporaryDirectory() as folder:
        target = Path(folder) / "Tests/EnterpriseControls.olean"
        target.parent.mkdir()
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([folder, str(PROJECT / ".lake/build/lib/lean")]))
        run(lean, "-o", target, "Tests/EnterpriseControls.lean", env=env)
        for module in modules:
            print("Kernel check", module, flush=True)
            run(lean.with_name("leanchecker" + lean.suffix), module, env=env)
    report = out / "comparison.json"
    print(run(sys.executable, "-X", "utf8", "-B", "runtime/test_enterprise.py",
              args.source.resolve(), report, timeout=1800), flush=True)
    profiles = json.loads(report.read_bytes())["profiles"]
    if set(profiles) != {"research", "prior-use"} or expected != check_baseline():
        raise SystemExit("missing scenario or changed enterprise baseline")
    for name, data in profiles.items():
        m = data["measurement"]
        if expected[name] != dict(total=m["total"], definition=m["definition"]) or m["passed"] != m["total"]:
            raise SystemExit(f"changed or incomplete measurement for {name}")
    (out / "validation.json").write_text(json.dumps(dict(
        toolchain=(PROJECT / "lean-toolchain").read_text().strip(), kernelChecked=modules,
        comparisons={k: v["measurement"]["passed"] for k, v in profiles.items()},
        provider="synthetic", infrastructureMutation=False), indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
