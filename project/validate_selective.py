"""Verify AL-03 theorems and compare scoped replay with the full signed-fixture oracle."""
import argparse
import json
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from validate_adequacy import PROJECT, run


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--source", type=Path, required=True, help="AL-02 replay directory")
    args = parser.parse_args()
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=False)
    run("lake", "build", "argument_review", "+AssuranceLean.Selective", "+AssuranceLean.Language")
    prefix = Path(run("lake", "env", "lean", "--print-prefix"))
    lean = prefix / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    checker = lean.with_name("leanchecker" + lean.suffix)
    modules = ["AssuranceLean.Selective", "Tests.SelectiveControls"]
    with TemporaryDirectory() as folder:
        target = Path(folder) / "Tests/SelectiveControls.olean"
        target.parent.mkdir()
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([folder, str(PROJECT / ".lake/build/lib/lean")]))
        run(lean, "-o", target, "Tests/SelectiveControls.lean", env=env)
        for module in modules:
            print("Kernel check", module, flush=True)
            run(checker, module, env=env)
    print(run(sys.executable, "-X", "utf8", "-B", "runtime/test_selective.py", args.source.resolve(),
              out / "timeline.json", timeout=1800), flush=True)
    (out / "validation.json").write_text(json.dumps(dict(
        toolchain=(PROJECT / "lean-toolchain").read_text().strip(), kernelChecked=modules,
        incrementalReplay="passed", fullReplay="passed", independentOracle="passed"),
        indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
