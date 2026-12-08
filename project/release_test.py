"""Compare the built increment theorem and a separately built True control."""
import json
import platform
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
GOOD = "IncrementTest.Solution"
WEAK = "IncrementTest.Weak"


def run(args, source=None):
    print("$", subprocess.list2cmdline(args), flush=True)
    if source:
        print(source, end="")
    result = subprocess.run(args, cwd=ROOT, input=source, encoding="utf-8",
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=300)
    print(result.stdout, end="")
    print(f"[exit {result.returncode}]", flush=True)
    return result


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def ascription(module):
    # The proof term is exactly the exported constant. Bind the reference to
    # the certified runner itself so a disconnected value wrapper cannot pass.
    source = f"""import IncrementTest.Reference
import {module}
set_option warningAsError true
example : IncrementStatement (fun n => (incVerified.run n).value) := @incrementCorrect
"""
    return run(["lake", "env", "lean", "--stdin"], source)


def main():
    version = run(["lake", "env", "lean", "--version"])
    require(version.returncode == 0 and "version 4.35.0," in version.stdout,
            "expected the pinned Lean 4.35.0")
    for module in ("IncrementTest.Challenge", GOOD, WEAK):
        require(run(["lake", "build", "+" + module]).returncode == 0,
                f"could not independently build {module}")

    good = run(["lake", "comparator", "--config=comparator.json"])
    if platform.system() != "Linux" and good.returncode == 2 and "needs Linux namespaces" in good.stdout:
        print("Windows/macOS fallback: Lean type ascription of the compiled theorem")
        require(ascription(GOOD).returncode == 0, "generated theorem failed the reference")
        weak = ascription(WEAK)
        require(weak.returncode == 1 and "type mismatch" in weak.stdout.lower()
                and all(s in weak.stdout for s in ("incrementCorrect", "True", "IncrementStatement")),
                "weak theorem did not fail at the expected type ascription")
    else:
        require(good.returncode == 0, "comparator could not accept the generated theorem")
        config = json.loads((ROOT / "comparator.json").read_text())
        config["solution_module"] = WEAK
        with TemporaryDirectory(dir=ROOT) as directory:
            path = Path(directory) / "weak.json"
            path.write_text(json.dumps(config), encoding="utf-8")
            weak = run(["lake", "comparator", "--config=" + str(path)])
        require(weak.returncode == 1 and
                "theorem statement do not match: 'incrementCorrect'" in weak.stdout,
                "comparator did not reject the weak theorem for a statement mismatch")
    print("PASS: generated theorem accepted and independently compiled True control rejected")


if __name__ == "__main__":
    try:
        main()
    except (RuntimeError, OSError, subprocess.TimeoutExpired) as error:
        sys.exit(str(error))
