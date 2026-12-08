"""Rebuild and validate v0.14. Keep evidence outside the source tree."""
import argparse
import hashlib
import json
from pathlib import Path
import sqlite3
import subprocess
import sys
from test import audit

ROOT = Path(__file__).resolve().parent

def run(out):
    if out.is_relative_to(ROOT):
        raise ValueError("choose an output directory outside the source tree")
    out.mkdir(parents=True,exist_ok=False)
    commands = []
    def check(label,args):
        p=subprocess.run(args,cwd=ROOT,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        (out/(label+".txt")).write_bytes(p.stdout)
        commands.append(dict(check=label,args=args,exit=p.returncode))
        (out/"commands.json").write_text(json.dumps(commands,indent=2),encoding="utf-8")
        print(label,p.returncode,flush=True)
        if p.returncode:
            raise RuntimeError(p.stdout.decode("utf-8","replace")[-3500:])
        return p.stdout.decode("utf-8","replace")
    py=[sys.executable,"-X","utf8","-B"]
    version=check("lean-version",["lake","env","lean","--version"])
    if "version 4.35.0," not in version: raise ValueError(version)
    check("lake-build",["lake","build"])
    check("adapter-build",py+["adapters/build.py"])
    proofs=check("proof-controls",["lake","env","lean","Tests/Adapters.lean"])
    audit(proofs,{"AssuranceRuntime.Adapter.correspondence","AssuranceRuntime.Adapter.transfer_balances"})
    check("adapter-kernel",["lake","env","leanchecker","AssuranceRuntime.Adapter"])
    check("application-controls",py+["runtime/validate_adapters.py",str(out/"applications")])
    check("boundary-controls",py+["runtime/validate_boundaries.py",str(out/"boundaries")])
    check("prior-milestones",py+["validate.py",str(out/"regression")])
    manifest={p.relative_to(ROOT).as_posix():hashlib.sha256(p.read_bytes()).hexdigest()
              for p in sorted(ROOT.rglob("*")) if p.is_file() and
              not set(p.relative_to(ROOT).parts).intersection({".lake","__pycache__"})}
    (out/"source-sha256.json").write_text(json.dumps(manifest,indent=2),encoding="utf-8")
    print("PASS",len(commands),"commands. SQLite",sqlite3.sqlite_version,flush=True)

if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("output",type=Path)
    run(ap.parse_args().output.resolve())
