"""Replay the CodeGuard model, trusted local Git fixtures and advisory diagnostic lifecycle."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from validate_adequacy import PROJECT, run


def baseline():
    pins = json.loads((PROJECT / "codeguard-baseline.json").read_bytes())
    if pins["schema"] != "codeguard-baseline/1" or not pins["files"]:
        raise SystemExit("missing CodeGuard baseline")
    for name, expected in pins["files"].items():
        source = (PROJECT / name).resolve()
        if not source.is_relative_to(PROJECT) or hashlib.sha256(source.read_bytes()).hexdigest() != expected:
            raise SystemExit(f"review required for changed CodeGuard input {name}")
    return pins


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--source", type=Path, required=True, help="fresh AL-02 evidence")
    args = parser.parse_args()
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=False)
    pins = baseline()
    run("lake", "build", "codeguard_check", "guarded_review", "argument_review", "+AssuranceLean.Language")
    prefix = Path(run("lake", "env", "lean", "--print-prefix"))
    lean = prefix / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    modules = ["AssuranceRuntime.CodeGuard", "Tests.CodeGuardControls"]
    with TemporaryDirectory() as folder:
        target = Path(folder) / "Tests/CodeGuardControls.olean"
        target.parent.mkdir()
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([folder, str(PROJECT / ".lake/build/lib/lean")]))
        run(lean, "-o", target, "Tests/CodeGuardControls.lean", env=env)
        for module in modules:
            print("Kernel check", module, flush=True)
            run(lean.with_name("leanchecker" + lean.suffix), module, env=env)
    run(sys.executable, "-X", "utf8", "-B", "runtime/test_codeguard.py", args.source.resolve(), out,
        timeout=1500)
    profiles = json.loads((out / "results.json").read_bytes())
    if set(profiles) != {"research", "prior-use"} or baseline() != pins:
        raise SystemExit("missing scenario or changed runner")
    run("node", "--check", "codeguard-vscode/extension.js")
    print(run("node", "codeguard-vscode/test.js", out / "research-view.json", out / "prior-use-view.json"))
    summary = {}
    for name, record in profiles.items():
        original = record["original"]
        summary[name] = dict(witness=original["challenge"]["witness"], decision=record["decision"]["reason"],
                             corrected=record["repair"]["checked"]["witness"], effects=record["effects"],
                             stale=record["stale"], tools={r["tool"]: r["status"] for r in original["reports"]})
    (out / "validation.json").write_text(json.dumps(dict(
        toolchain=(PROJECT / "lean-toolchain").read_text().strip(), kernelChecked=modules, profiles=summary,
        gateComparisons=512, candidateExecution=False, liveMerge=False), indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
