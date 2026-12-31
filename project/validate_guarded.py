"""Check AL-04 and optionally replay a redacted JSONL scenario transcript against fresh stores."""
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
    parser.add_argument("--source", type=Path, required=True, help="fresh AL-02 replay directory")
    parser.add_argument("--replay", type=Path, help="require the same ordered synthetic JSONL results")
    args = parser.parse_args()
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=False)
    run("lake", "build", "guarded_review", "argument_review", "+AssuranceLean.Language")
    prefix = Path(run("lake", "env", "lean", "--print-prefix"))
    lean = prefix / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    checker = lean.with_name("leanchecker" + lean.suffix)
    modules = ["AssuranceRuntime.GuardedReview", "Tests.GuardControls"]
    with TemporaryDirectory() as folder:
        target = Path(folder) / "Tests/GuardControls.olean"
        target.parent.mkdir()
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([folder, str(PROJECT / ".lake/build/lib/lean")]))
        run(lean, "-o", target, "Tests/GuardControls.lean", env=env)
        for module in modules:
            print("Kernel check", module, flush=True)
            run(checker, module, env=env)
    trace = out / "staging.jsonl"
    result = run(sys.executable, "-X", "utf8", "-B", "runtime/test_guarded.py",
                 args.source.resolve(), trace, timeout=1800)
    print(result, flush=True)
    if args.replay and trace.read_bytes() != args.replay.read_bytes():
        raise SystemExit("guarded replay transcript mismatch")
    profiles = [json.loads(line)["profile"] for line in trace.read_bytes().splitlines()]
    if profiles != ["research", "prior-use"]:
        raise SystemExit("missing profile")
    (out / "validation.json").write_text(json.dumps(dict(
        toolchain=(PROJECT / "lean-toolchain").read_text().strip(), kernelChecked=modules,
        profiles=profiles, correspondence=result.splitlines(), managedEffect="local review inbox",
        externalDelivery=False), indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
