"""Check the review gate, exercise signed cases and kernel-check the generated replay."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from validate_adequacy import PROJECT, run


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="fresh output directory")
    output = parser.parse_args().output.resolve()
    if output.exists():
        parser.error("choose a fresh output directory")
    python = [sys.executable, "-X", "utf8", "-B"]
    print("Building the evidence and resolution gates", flush=True)
    run("lake", "build", "revalidate", "resolve_review", "+AssuranceLean")
    prefix = Path(run("lake", "env", "lean", "--print-prefix"))
    lean = prefix / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    checker = lean.with_name("leanchecker" + lean.suffix)
    checked = []
    with TemporaryDirectory() as folder:
        root = Path(folder)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([folder, str(PROJECT / ".lake/build/lib/lean")]))

        def check(module):
            print("Kernel check", module, flush=True)
            run(checker, module, env=env)
            checked.append(module)

        check("AssuranceLean.Resolution")
        check("ResolutionGate")
        (root / "Tests").mkdir()
        run(lean, "-o", root / "Tests/ResolutionControls.olean", "Tests/ResolutionControls.lean", env=env)
        check("Tests.ResolutionControls")
        print("Checking signed closure controls", flush=True)
        print(run(*python, "runtime/test_resolution.py", "-v"), flush=True)
        demo = [*python, "runtime/demo_resolution.py", output]
        print(run(*demo), flush=True)
        run(*demo, "--verify")
        replay = output / "ResolutionReplay.lean"
        run(lean, "-R", output, "-o", root / "ResolutionReplay.olean", replay, env=env)
        check("ResolutionReplay")
    source = replay.read_text(encoding="utf-8")
    with (output / "validation.json").open("x", encoding="utf-8") as stream:
        json.dump(dict(toolchain=(PROJECT / "lean-toolchain").read_text().strip(), kernelChecked=checked,
                       hostControls="passed", readOnlyReplay="passed",
                       closures=source.count("_closed :"), omittedRecordChecks=source.count("_needs_inspection :"),
                       replaySha256=hashlib.sha256(replay.read_bytes()).hexdigest()), stream, indent=2)
    print(output / "report.md")


if __name__ == "__main__":
    main()
