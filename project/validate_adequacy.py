"""Compile and kernel-recheck the generic studies. Run from project/ with the pinned toolchain."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

PROJECT = Path(__file__).resolve().parent


def run(*args, env=None, timeout=600):
    result = subprocess.run(args, cwd=PROJECT, env=env, capture_output=True, encoding="utf-8", timeout=timeout)
    if result.returncode:
        raise SystemExit(result.stdout + result.stderr or str(args))
    return result.stdout.strip()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="fresh JSON output file")
    path = parser.parse_args().output
    if path.exists():
        parser.error("choose a fresh output file")
    print("Checking host search", flush=True)
    run(sys.executable, "-B", "runtime/test_adequacy.py")
    print("Building adequacy library", flush=True)
    run("lake", "build", "+AssuranceLean.Adequacy", "+AssuranceRuntime.Refunds")
    prefix = Path(run("lake", "env", "lean", "--print-prefix"))
    lean = prefix / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    checker = lean.with_name("leanchecker" + lean.suffix)
    outputs = {}
    with TemporaryDirectory() as folder:
        root = Path(folder)
        (root / "Tests").mkdir()
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([folder, str(PROJECT / ".lake/build/lib/lean")]))
        run(checker, "AssuranceLean.Adequacy", env=env)
        for name in ["AdequacyControls", "RefundRetryLaw", "RefundAdequacy"]:
            print("Checking", name, flush=True)
            olean = root / "Tests" / f"{name}.olean"
            text = run(lean, "-o", olean, f"Tests/{name}.lean", env=env)
            run(checker, "Tests." + name, env=env)
            outputs[name] = text.splitlines()
    with path.open("x", encoding="utf-8", newline="\n") as stream:
        json.dump(dict(schema="assurance.adequacy.regressions/1", toolchain=(PROJECT / "lean-toolchain").read_text().strip(),
                       hostTests="passed", kernelChecked=["AssuranceLean.Adequacy"] + ["Tests." + n for n in outputs],
                       results=outputs), stream, indent=2, ensure_ascii=False)
        stream.write("\n")
    print(path)


if __name__ == "__main__":
    main()
