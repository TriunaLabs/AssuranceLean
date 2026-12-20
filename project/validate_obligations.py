"""Infer obligations, replay both signed histories and kernel-check the concrete results."""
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
        parser.error("choose a fresh directory")
    print("Building gates", flush=True)
    run("lake", "build", "revalidate", "resolve_review", "minimum_evidence", "derive_obligations", "+AssuranceLean")
    python = [sys.executable, "-X", "utf8", "-B"]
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

        check("AssuranceLean.Obligations")
        check("ObligationGate")
        (root / "Tests").mkdir()
        run(lean, "-o", root / "Tests/ObligationControls.olean", "Tests/ObligationControls.lean", env=env)
        check("Tests.ObligationControls")
        print("Checking graph and review controls", flush=True)
        run(*python, "runtime/test_obligations.py")
        demo = [*python, "runtime/demo_obligations.py", output]
        print(run(*demo), flush=True)
        run(*demo, "--verify")
        replay = output / "ObligationReplay.lean"
        run(lean, "-R", output, "-o", root / "ObligationReplay.olean", replay, env=env)
        check("ObligationReplay")
    source = replay.read_text(encoding="utf-8").splitlines()
    proofs = [s for s in source if s.startswith("theorem ")]
    with (output / "validation.json").open("x", encoding="utf-8") as stream:
        json.dump(dict(toolchain=(PROJECT / "lean-toolchain").read_text().strip(), kernelChecked=checked,
                       hostControls="passed", signedReplay="passed", theorems=len(proofs),
                       derivations=sum("_rule" in s for s in proofs), closures=sum("_closed" in s for s in proofs),
                       minima=sum("_minimum" in s for s in proofs),
                       replaySha256=hashlib.sha256(replay.read_bytes()).hexdigest()), stream, indent=2)
    print(output / "report.md")


if __name__ == "__main__":
    main()
