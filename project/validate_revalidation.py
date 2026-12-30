"""Build the shared evidence gate, audit its proofs and exercise both synthetic profiles."""
import argparse
import json
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from validate_adequacy import PROJECT, run


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="fresh replay directory")
    output = parser.parse_args().output.resolve()
    if output.exists():
        parser.error("choose a fresh output directory")
    python = [sys.executable, "-X", "utf8", "-B"]
    print("Building evidence gate", flush=True)
    run("lake", "build", "revalidate", "argument_review", "+AssuranceLean.Adequacy",
        "+AssuranceLean.AutomaticRevalidation")
    prefix = Path(run("lake", "env", "lean", "--print-prefix"))
    lean = prefix / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    checker = lean.with_name("leanchecker" + lean.suffix)
    modules = ["AssuranceLean.Revalidation", "AssuranceLean.AutomaticRevalidation",
               "AssuranceLean.Arguments", "ArgumentGate", "RevalidationGate", "Tests.RevalidationControls"]
    with TemporaryDirectory() as folder:
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([folder, str(PROJECT / ".lake/build/lib/lean")]))
        target = Path(folder) / "Tests/RevalidationControls.olean"
        target.parent.mkdir()
        study = run(lean, "-o", target, "Tests/RevalidationControls.lean", env=env)
        print(study, flush=True)
        for module in modules:
            print("Kernel check", module, flush=True)
            run(checker, module, env=env)
    run(*python, "runtime/test_revalidation.py")
    run(*python, "runtime/test_automatic_revalidation.py")
    print(run(*python, "runtime/test_support_changes.py"), flush=True)
    # The two signed histories each include repeated full native replay on Windows.
    print(run(*python, "runtime/test_arguments.py", output.parent / (output.name + "-arguments.json"),
              timeout=1500), flush=True)
    print("Replaying signed synthetic evidence", flush=True)
    print(run(*python, "runtime/demo_revalidation.py", output), flush=True)
    run(*python, "runtime/demo_revalidation.py", output, "--verify")
    print("Running automatic revalidation workers", flush=True)
    automatic = output / "automatic"
    print(run(*python, "runtime/demo_automatic_revalidation.py", automatic), flush=True)
    run(*python, "runtime/demo_automatic_revalidation.py", automatic, "--verify")
    with (output / "validation.json").open("x", encoding="utf-8") as stream:
        json.dump(dict(toolchain=(PROJECT / "lean-toolchain").read_text().strip(), kernelChecked=modules,
                       hostControls="passed", readOnlyReplay="passed", automaticReplay="passed",
                       study=study.splitlines()),
                  stream, indent=2, ensure_ascii=False)
    print(output / "report.json")
    print(automatic / "report.md")


if __name__ == "__main__":
    main()
