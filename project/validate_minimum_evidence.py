"""Build and kernel-check the finite minimum evidence planner and synthetic replays."""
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
    print("Building the three gates", flush=True)
    run("lake", "build", "revalidate", "resolve_review", "minimum_evidence", "+AssuranceLean")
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

        check("AssuranceLean.MinimumEvidence")
        check("MinimumEvidenceGate")
        (root / "Tests").mkdir()
        run(lean, "-o", root / "Tests/MinimumEvidenceControls.olean", "Tests/MinimumEvidenceControls.lean", env=env)
        check("Tests.MinimumEvidenceControls")
        print("Checking the planner against the resolution gate", flush=True)
        run(*python, "runtime/test_minimum_evidence.py")
        demo = [*python, "runtime/demo_minimum_evidence.py", output]
        print(run(*demo), flush=True)
        run(*demo, "--verify")
        replay = output / "MinimumReplay.lean"
        print("Compiling concrete minimum sets", flush=True)
        run(lean, "-R", output, "-o", root / "MinimumReplay.olean", replay, env=env)
        check("MinimumReplay")
    with (output / "validation.json").open("x", encoding="utf-8") as stream:
        json.dump(dict(toolchain=(PROJECT / "lean-toolchain").read_text().strip(), kernelChecked=checked,
                       hostControls="passed", signedReplay="passed",
                       exactResults=replay.read_text(encoding="utf-8").count("_exact :"),
                       replaySha256=hashlib.sha256(replay.read_bytes()).hexdigest()), stream, indent=2)
    print(output / "report.md")


if __name__ == "__main__":
    main()
