"""Check public crosswalk integrity. Optionally compare with the private source document."""
import argparse
from collections import Counter
import hashlib
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
SOURCE = "8e37b696c85a0e2d1b56448516bf779bedfe48718a6587c4a81869eee2c12c85"
STATUS = {"existing-verified", "existing-unverified", "candidate", "integration-blocked",
          "local-prototype-port-needed", "superseded", "not-applicable"}


def inventory():
    """Frozen 2026-12-30 ID ranges, including three separate external interfaces."""
    ids = {"R-17", "QIE-GEN-033", "QIE-GEN-034", "QIE-GEN-035"}
    for i, count in enumerate([0, 3, 4, 3, 3, 3, 3, 3, 3, 0, 3, 5, 2, 0, 3, 0]):
        ids.add(f"AL-{i:02}")
        ids.update(f"AL-{i:02}.{j}" for j in range(1, count + 1))
    for prefix, count in {"AL-GEN-0": 57, "AC-": 18, "K-": 8, "CG-I": 12, "SEA-I": 14,
                          "SEA-T": 15, "IG-": 16, "MG-": 12, "RS-": 9, "LG-": 3,
                          "PA-": 2, "PU-": 3}.items():
        ids.update(f"{prefix}{j:02}" for j in range(1, count + 1))
    return ids


def check(document, source=None):
    expected = inventory()
    if SOURCE not in document:
        raise ValueError("missing source commitment")
    if source is not None:
        if hashlib.sha256(source).hexdigest() != SOURCE:
            raise ValueError("different specification revision")
        text = source.decode("utf-8-sig")
        found = set(re.findall(r"^(?:\| |### )([A-Z]+(?:-[A-Z]+)*-[A-Z]*\d+(?:\.\d+)?) ", text, re.M))
        if "QIE-GEN-033/034/035" in text:
            found.update({"QIE-GEN-033", "QIE-GEN-034", "QIE-GEN-035"})
        if "R-17" in text:
            found.add("R-17")
        if found != expected:
            raise ValueError(f"source inventory differs {found ^ expected}")
    index, entries = document.split("## Requirement ledger\n")
    refs = set()
    for key, path, test in re.findall(r"^\| (\w+) \| \[source\]\(([^)]+)\) \| \[check\]\(([^)]+)\)", index, re.M):
        if key in refs:
            raise ValueError(f"duplicate evidence key {key}")
        for item in (path, test):
            target = (ROOT / item).resolve()
            if not target.is_relative_to(ROOT) or not target.is_file():
                raise ValueError(f"invalid reference {item}")
        refs.add(key)
    rows = {}
    for line in entries.splitlines():
        if not line.startswith("| ") or line.startswith(("| ID |", "| ---")):
            continue
        key, priority, deps, ref, state, gap = line.strip("|").strip().split(" | ")
        if key in rows or key not in expected:
            raise ValueError(f"duplicate or unknown ID {key}")
        if priority not in {"P0", "P1", "P2", "P0/P1", "mixed"} or ref not in refs or state not in STATUS or not gap:
            raise ValueError(f"invalid mapping {key}")
        if deps != "-" and any(d not in expected or d == key for d in deps.split(", ")):
            raise ValueError(f"invalid dependency {key}")
        rows[key] = state
    if rows.keys() != expected:
        raise ValueError(f"missing {expected - rows.keys()}")
    return Counter(rows.values())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path)
    args = parser.parse_args()
    report = check((ROOT / "GAPS.md").read_text(encoding="utf-8"), args.source.read_bytes() if args.source else None)
    print(sum(report.values()), "IDs mapped", dict(report))
