"""Build the supported Windows x64 adapter artifacts using installed compilers."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

PROJECT = Path(__file__).resolve().parents[1]
OUT = PROJECT/".lake/build/bin"

def build(source=None, out=None):
    source = source or PROJECT/"adapters"
    out = out or OUT
    out.mkdir(parents=True,exist_ok=True)
    csc = Path(os.environ["SystemRoot"])/"Microsoft.NET/Framework64/v4.0.30319/csc.exe"
    subprocess.run([str(csc),"/nologo","/optimize+","/platform:x64","/target:exe",
                    "/out:"+str(out/"payment-csharp.exe"),str(source/"Payment.cs")],cwd=PROJECT,check=True)
    sysroot = Path(subprocess.check_output(["rustc","--print","sysroot"],text=True).strip())
    version = subprocess.check_output(["rustc","-Vv"],text=True)
    flags = []
    if "host: x86_64-pc-windows-gnu" in version:
        linker = sysroot/"lib/rustlib/x86_64-pc-windows-gnu/bin/self-contained/x86_64-w64-mingw32-gcc.exe"
        flags = ["-C","linker="+str(linker),"-C","link-self-contained=yes"]
    subprocess.run(["rustc","--edition=2021",*flags,str(source/"site.rs"),"-o",str(out/"site-rust.exe")],
                   cwd=PROJECT,check=True)
    return dict(rust=version.splitlines()[0],csharp=subprocess.check_output([str(csc),"/help"],text=True,
                errors="replace").splitlines()[0],binaries={p:hashlib.sha256((out/p).read_bytes()).hexdigest()
                for p in ("payment-csharp.exe","site-rust.exe")})

if __name__ == "__main__":
    print(json.dumps(build(),indent=2))
