"""Read a local completion record, operator-trusted manifest and consumer-side file."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
from datetime import datetime, timezone
from stat import S_ISREG

PROJECT = Path(__file__).resolve().parents[1]


def document(path):
    try:
        value = json.loads(path.read_bytes())
    except (OSError, ValueError, UnicodeError):
        return {}
    return value if isinstance(value, dict) else {}


def observe(job, name, status_path, manifest_path, artifact_path):
    requested = {"job": job, "name": name}
    status = document(status_path)
    manifest = document(manifest_path)
    notes = []

    files = status.get("files")
    advertised = (isinstance(files, list) and
                  sum(isinstance(f, dict) and f.get("name") == name for f in files) == 1)
    completion = status.get("id")
    if status.get("status") != "done" or not advertised or not isinstance(completion, str) or not completion:
        completion = None
        notes.append("No usable completion record listing the requested file exactly once.")

    binding = None
    if (all(isinstance(manifest.get(k), str) and manifest[k] for k in ("job", "name", "sha256"))
            and re.fullmatch("[0-9a-f]{64}", manifest["sha256"])):
        binding = {"key": {"job": manifest["job"], "name": manifest["name"]}, "digest": manifest["sha256"]}
    if binding is None or binding["key"] != requested:
        notes.append("No valid operator manifest for the requested job and file.")

    try:
        if not S_ISREG(artifact_path.stat().st_mode):
            raise OSError("expected a regular file")
        with artifact_path.open("rb") as stream:
            actual = hashlib.file_digest(stream, "sha256").hexdigest()
    except OSError:
        actual = None
        notes.append("Consumer artifact unavailable.")

    evidence = dict(requested=requested, completion=completion, manifest=binding, readDigest=actual)
    checked = subprocess.run(["lake", "env", "lean", "--run", "ObserveArtifact.lean"],
                             cwd=PROJECT, input=json.dumps(evidence), capture_output=True, text=True)
    if checked.returncode:
        raise RuntimeError((checked.stderr or checked.stdout).strip())
    verdict = checked.stdout.strip()
    if verdict not in {"matched", "mismatch", "indeterminate"}:
        raise RuntimeError("unexpected response from Lean")
    return dict(observedAt=datetime.now(timezone.utc).isoformat(), verdict=verdict, evidence=evidence, notes=notes)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("job")
    parser.add_argument("name")
    for arg in ("status", "manifest", "artifact"):
        parser.add_argument(arg, type=Path)
    args = parser.parse_args()
    print(json.dumps(observe(args.job, args.name, args.status, args.manifest, args.artifact), indent=2))
