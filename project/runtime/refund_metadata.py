"""Format and source inspection shared by the refund receipt writer and reader."""
from pathlib import Path
import os
import re
import subprocess
import sys
import json

from records import digest, require

PROJECT = Path(__file__).resolve().parents[1]
SCHEMA = "assurance.receipt.refund/1"
MEDIA = "application/vnd.assurance.receipt.refund.v1+json"
TARGET = "refund_gate"
GATE = PROJECT / ".lake/build/bin" / (TARGET + (".exe" if os.name == "nt" else ""))
NAMES = ["AssuranceRuntime.Refunds." + n for n in
         ("refund_book_iff", "refund_history_within", "competing_refund_cannot_book")]
AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
METHOD = "post-commit SQLite read-only connection, committed rows in insertion order"


def output(command, project):
    return subprocess.run(command, cwd=project, capture_output=True, encoding="utf-8",
                          check=True, timeout=600).stdout.strip()


def toolchain(project):
    pin = (project / "lean-toolchain").read_text().strip()
    try:
        version = output(["lake", "env", "lean", "--version"], project)
    except subprocess.CalledProcessError as exc:
        raise OSError("could not start the pinned Lean toolchain") from exc
    parsed = re.match(r"Lean \(version ([^,]+), ([^,]+),", version)
    if not parsed or pin != "leanprover/lean4:v" + parsed[1]:
        raise OSError("pinned Lean toolchain unavailable")
    return pin, parsed[2]


def proof_metadata(project, *, recheck):
    # Build current sources before checking their oleans, including in mutation controls.
    output(["lake", "build", "+AssuranceRuntime.RefundRequirement"], project)
    if recheck:
        prefix = Path(output(["lake", "env", "lean", "--print-prefix"], project))
        checker = prefix / "bin" / ("leanchecker.exe" if os.name == "nt" else "leanchecker")
        if not checker.is_file():
            raise OSError("leanchecker missing from the pinned toolchain")
        output(["lake", "env", str(checker), "AssuranceRuntime.Refunds"], project)
    return json.loads(output(["lake", "env", "lean", "--run", "RefundReceiptInfo.lean",
                              sys.executable], project))


def emission_metadata(project=PROJECT, gate=GATE):
    pin, triple = toolchain(project)
    metadata = proof_metadata(project, recheck=False)
    require([t["name"] for t in metadata["theorems"]] == NAMES and
            all(set(t["axioms"]) <= AXIOMS for t in metadata["theorems"]), "unexpected proof inventory")
    commit = output(["git", "rev-parse", "HEAD"], project)
    gate_sources = ["RefundGate.lean", "AssuranceRuntime/Refunds.lean",
                    "AssuranceRuntime/LLMContracts.lean", "lakefile.lean", "lean-toolchain"]
    require(not output(["git", "status", "--porcelain", "--", *gate_sources], project),
            "commit the refund gate sources before issuing a source revision")
    metadata["gate"] = dict(target=TARGET, sha256=digest(gate.read_bytes()), platform=triple,
                            toolchain=pin, commit=commit)
    return metadata
