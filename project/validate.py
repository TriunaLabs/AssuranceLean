"""Validate the three original milestones in order and retain machine-readable evidence."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}


def run(out):
    out.mkdir(parents=True, exist_ok=False)
    commands=[]
    def check(stage, label, cmd):
        proc=subprocess.run(cmd, cwd=ROOT,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        log=out/(label+".txt")
        log.write_bytes(proc.stdout)
        commands.append(dict(stage=stage, name=label, command=cmd, exit=proc.returncode, log=log.name))
        (out/"commands.json").write_text(json.dumps(commands,indent=2)+"\n",encoding="utf-8")
        print(stage,label,proc.returncode,flush=True)
        if proc.returncode:
            raise RuntimeError(proc.stdout.decode("utf-8","replace")[-3000:])
        return proc.stdout.decode("utf-8")
    lean=["lake","env","lean"]
    py=[sys.executable,"-X","utf8","-B"]
    version=check("toolchain","version",lean+["--version"])
    if "version 4.35.0," not in version: raise ValueError(version)
    check("v0.11","tactics-build",["lake","build","+AssuranceLean.ProofConstruction"])
    check("v0.11","construction",lean+["Tests/Construction.lean"])
    check("v0.11","tactics-kernel",["lake","env","leanchecker","AssuranceLean.ProofConstruction"])
    check("v0.12","library-build",["lake","build","AssuranceLib"])
    check("v0.12","library-controls",lean+["Tests/Library.lean"])
    check("v0.12","proof-reuse",lean+["Tests/Reuse.lean"])
    rows=json.loads(check("v0.12","catalog",lean+["Tests/Catalog.lean"]))
    review=json.loads((ROOT/"AssuranceLib/review.json").read_bytes())
    if {r["name"] for r in rows} != set(review) or len(rows)!=len(review):
        raise ValueError("review records and searchable exports differ")
    for row in rows:
        if set(row["axioms"])-ALLOWED or not all(row[k] for k in ("usage","directDependencies","type")):
            raise ValueError("unreviewed export: "+row["name"])
        row.update(review[row["name"]])
    (out/"assurancelib.json").write_text(json.dumps(rows,indent=2)+"\n",encoding="utf-8")
    check("v0.12","library-kernel",["lake","env","leanchecker","AssuranceLib"])
    check("v0.13","default-build",["lake","build"])
    audit=check("v0.13","runtime-proof-controls",lean+["Tests/Runtime.lean"])
    from test import audit as audit_axioms
    audit_axioms(audit,{"AssuranceRuntime.plan_iff","AssuranceRuntime.boundary_guard"})
    check("v0.13","runtime-kernel",["lake","env","leanchecker","AssuranceRuntime.Authority"])
    check("v0.13","authority-integration",py+["runtime/test_authority.py"])
    check("v0.13","wall-clock-demo",py+["runtime/demo_live.py",str(out/"live")])
    check("regression","harness",py+["test.py","--self-test"])
    check("regression","native",py+["test.py","--results",str(out/"native.json")])
    files={}
    for p in sorted(ROOT.rglob("*")):
        if p.is_file() and not {".lake","__pycache__"}.intersection(p.relative_to(ROOT).parts):
            files[p.relative_to(ROOT).as_posix()]=hashlib.sha256(p.read_bytes()).hexdigest()
    (out/"source-sha256.json").write_text(json.dumps(files,indent=2)+"\n",encoding="utf8")
    return commands


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("output", type=Path,help="fresh results directory outside the project")
    out=parser.parse_args().output.resolve()
    if out.is_relative_to(ROOT):
        parser.error("results directory must be outside the hashed project source")
    run(out)

