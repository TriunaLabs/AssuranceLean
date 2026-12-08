"""Reproduce render completion controls with independent expectations and real file reads."""
import argparse
import hashlib
import json
from pathlib import Path
from observe_artifact import observe


def save(path, data):
    path.write_text(json.dumps(data, indent=2) + "\n", encoding="utf8")


def run(out):
    out.mkdir(parents=True, exist_ok=False)
    job, name = "job-41", "captions.vtt"
    original = b"WEBVTT\n\n00:00.000 --> 00:01.000\nScene one\n"
    swapped = original.replace(b"one", b"two")
    digest = hashlib.sha256(original).hexdigest()
    manifest = dict(job=job, name=name, sha256=digest)
    complete = dict(id=job, status="done", files=[dict(name=name, sha256=digest)])
    cases = [
        ("genuine", complete, manifest, original, "matched"),
        ("swapped-bytes", complete, manifest, swapped, "mismatch"),
        ("wrong-job", dict(complete, id="job-42"), manifest, original, "mismatch"),
        ("missing-manifest", complete, None, original, "indeterminate"),
        ("wrong-binding", complete, dict(manifest, name="poster.png"), original, "indeterminate"),
        ("unreadable", complete, manifest, None, "indeterminate"),
        ("pending", dict(complete, status="running"), manifest, original, "indeterminate"),
        ("ambiguous", dict(complete, files=complete["files"] * 2), manifest, original, "indeterminate"),
    ]
    results = {}
    for label, status, expected, content, want in cases:
        folder = out / label
        folder.mkdir()
        save(folder / "status.json", status)
        if expected is not None:
            save(folder / "manifest.json", expected)
        if content is not None:
            (folder / name).write_bytes(content)
        receipt = observe(job, name, folder / "status.json", folder / "manifest.json", folder / name)
        save(folder / "receipt.json", receipt)
        results[label] = receipt["verdict"]
        if results[label] != want:
            raise ValueError(f"{label}: expected {want}, observed {results[label]}")
    save(out / "verdicts.json", results)
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    run(parser.parse_args().output)
