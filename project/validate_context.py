"""Kernel replay and scoped host controls for both domains."""
import argparse
from hashlib import sha256
import platform
import json
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from validate_adequacy import PROJECT, run


def manifest(out,source,modules):
    def fingerprint(path):
        return sha256(path.read_bytes()).hexdigest()
    sources = ["ContextGate.lean","validate_context.py","studio.py","check_audit.py",
               "lean-toolchain","lakefile.lean","runtime/requirements.txt"]
    sources.extend(name.replace(".","/")+".lean" for name in modules)
    sources.extend("runtime/"+k+".py" for k in ("continuation","custody","disclosure","inquiry",
                   "profiles","test_context","guarded_review","test_guarded","test_selective","curriculum_replay",
                   "test_completeness","test_correspondence","test_reuse","context_broker","test_context_broker",
                   "context_recovery","test_context_recovery"))
    exe = PROJECT/".lake/build/bin"/("context_check.exe" if os.name=="nt" else "context_check")
    def tree(root):
        return {p.relative_to(root).as_posix():fingerprint(p) for p in sorted(root.rglob("*"))
                if p.is_file() and p.name!="manifest.json"}
    receipt = dict(schema="context-replay/1",platform=platform.system(),python=platform.python_version(),
                   command="python -B validate_context.py OUT --source COUNTERMODELS",
                   lean=run("lake","env","lean","--version"), binary=fingerprint(exe),
                   source={k:fingerprint(PROJECT/k) for k in sources},
                   inputs=tree(source),outputs=tree(out),sampleCountPerMetric=20)
    (out/"manifest.json").write_bytes(json.dumps(receipt,indent=2,sort_keys=True).encode())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output",type=Path)
    parser.add_argument("--source",type=Path,required=True)
    args = parser.parse_args()
    out = args.output.resolve()
    out.mkdir(parents=True,exist_ok=False)
    run("lake","build","context_check","guarded_review","argument_review","+AssuranceLean.Language")
    prefix = Path(run("lake","env","lean","--print-prefix"))
    lean = prefix / "bin" / ("lean.exe" if os.name=="nt" else "lean")
    modules = ["AssuranceRuntime.ContextGuard","AssuranceRuntime.Custody","AssuranceLean.Curriculum",
               "AssuranceLean.Completeness","AssuranceLean.Correspondence",
               "AssuranceLean.Profiles","AssuranceLean.EvidenceProfiles",
               "AssuranceRuntime.ContextReuse","Tests.ContextControls"]
    with TemporaryDirectory() as folder:
        target = Path(folder)/"Tests/ContextControls.olean"
        target.parent.mkdir()
        env = dict(os.environ,LEAN_PATH=os.pathsep.join([folder,str(PROJECT/".lake/build/lib/lean")]))
        run(lean,"-o",target,"Tests/ContextControls.lean",env=env)
        for name in modules:
            print("Kernel check",name,flush=True)
            run(lean.with_name("leanchecker"+lean.suffix),name,env=env)
    print(run(sys.executable,"-X","utf8","-B","runtime/test_completeness.py",out/"completeness.json"),
          flush=True)
    print(run(sys.executable,"-X","utf8","-B","runtime/test_correspondence.py",out/"correspondence.json"),
          flush=True)
    print(run(sys.executable,"-X","utf8","-B","runtime/test_reuse.py",out/"reuse.json"),flush=True)
    print(run(sys.executable,"-X","utf8","-B","runtime/test_context_broker.py",args.source.resolve(),
              out/"broker.json",timeout=1800),flush=True)
    print(run(sys.executable,"-X","utf8","-B","runtime/test_context_recovery.py",args.source.resolve(),
              out/"recovery.json",timeout=2400),flush=True)
    print(run(sys.executable,"-X","utf8","-B","runtime/test_context.py",args.source.resolve(),out,
              timeout=1800),flush=True)
    from studio import render
    run(sys.executable,"-X","utf8","-B","runtime/curriculum_replay.py",args.source.resolve(),out/"capsules.json")
    profiles = ["research","prior-use"]
    rows = [json.loads((out/(k+".json")).read_bytes()) for k in profiles]
    render(rows,out)
    report = dict(kernelChecked=modules,profiles=profiles,externalDelivery=False,
                  events=[r["watermark"] for r in rows],latencyNs=[r["latencyNs"] for r in rows],
                  invoice=[r["packets"]["invoiceCases"] for r in rows])
    (out/"validation.json").write_bytes((json.dumps(report,indent=2)+"\n").encode())
    manifest(out,args.source.resolve(),modules)


if __name__=="__main__":
    main()
