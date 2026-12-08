"""Inspect the SQL transfer property and replay SQL-only changes."""
import argparse
from contextlib import closing
import hashlib
import json
from pathlib import Path
import re
import sqlite3
import subprocess
import sys
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parent / "project"
BASE_SQL = "f5d0043ac5ebe87b666494c01b7f12f1cd5da1cded76f9da08d209f79268f2b8"
PROPERTY = "SQL charge and audit both equal the requested transfer amount"
QUERY = "SELECT effect, units FROM application_events WHERE tenant=? AND attempt=? ORDER BY rowid"
POSTINGS = "SELECT account, delta FROM ledger_entries WHERE tenant=? AND attempt=? ORDER BY delta"
PARAMS = ("demo","sql-accept")
BINS = ("adapter_check.exe","assurance_gate.exe","site-rust.exe","payment-csharp.exe")
SOURCE_FILES = ("runtime/applications.py","runtime/authority.py","runtime/documents.py","runtime/records.py",
                "runtime/validate_adapters.py","runtime/requirements.txt","adapters/build.py",
                "adapters/local_site.py","adapters/serve.py")
GATE = "AssuranceRuntime.Adapter.correspondence"
OLD = "'charge',:payer,:payee,:units"
NEW = "'charge',:payer,:payee,:units+1"


def insist(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def filehash(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f,"sha256").hexdigest()


def save(path, value):
    path.write_text(json.dumps(value,indent=2,ensure_ascii=True)+"\n",encoding="utf8")


def query_store(path):
    with closing(sqlite3.connect(path.resolve().as_uri()+"?mode=ro",uri=True)) as db:
        rows = db.execute(QUERY,PARAMS).fetchall()
        postings = db.execute(POSTINGS,PARAMS).fetchall()
        return {"rows":[list(r) for r in rows],"postings":[list(r) for r in postings]}


def lean_sources(starts):
    found = set()
    todo = list(starts)
    while todo:
        name = todo.pop()
        if name in found:
            continue
        found.add(name)
        for module in re.findall(r"^import\s+([\w.]+)", (PROJECT/name).read_text(encoding="utf-8-sig"), re.M):
            child = module.replace(".", "/") + ".lean"
            if (PROJECT/child).is_file():
                todo.append(child)
    return found


def pins(names):
    return {name: filehash(PROJECT/name) for name in sorted(names)}


def baseline_id(record):
    return sha(json.dumps(record, sort_keys=True, separators=(",", ":")).encode())


def initialize(root):
    from importlib.util import module_from_spec, spec_from_file_location
    sql = PROJECT/"adapters/payment.sql"
    insist(filehash(sql) == BASE_SQL, "initialize from the released payment.sql")
    root.mkdir(parents=True, exist_ok=False)
    commands = []
    def check(label, args):
        result = subprocess.run(args, cwd=PROJECT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        (root/(label+".log")).write_bytes(result.stdout)
        commands.append(dict(label=label, exit=result.returncode, sha256=sha(result.stdout)))
        save(root/"commands.json", commands)
        result.check_returncode()
        return result.stdout.decode("utf8", errors="replace")
    version = check("version", ["lake","env","lean","--version"])
    insist("version 4.35.0," in version, "Lean 4.35.0 required")
    check("build", ["lake","build"])
    check("adapters", [sys.executable,"-B","adapters/build.py"])
    proof = check("proof", ["lake","env","lean","Tests/Adapters.lean"])
    spec = spec_from_file_location("assurance_test", PROJECT/"test.py")
    audit = module_from_spec(spec)
    spec.loader.exec_module(audit)
    audit.audit(proof, {GATE, "AssuranceRuntime.Adapter.transfer_balances"})
    check("kernel", ["lake","env","leanchecker","AssuranceRuntime.Adapter"])
    record = dict(sql=BASE_SQL, theorem=GATE, commands=commands,
        proof=pins(lean_sources(["Tests/Adapters.lean"]) | {"lakefile.lean","lean-toolchain","lake-manifest.json","test.py"}),
        runtime=pins(lean_sources(["AdapterCheck.lean","RuntimeGate.lean"]) | set(SOURCE_FILES) |
            {"adapters/Payment.cs","adapters/site.rs"} | {".lake/build/bin/"+n for n in BINS}))
    record["release"] = baseline_id(record)
    insist(replay(sql, root/"controls", record) == 0, "baseline controls failed")
    save(root/"baseline.json", record)


def load_baseline(root):
    record = json.loads((root/"baseline.json").read_bytes())
    digest = record.pop("release")
    insist(baseline_id(record) == digest and record["sql"] == BASE_SQL, "baseline identity mismatch")
    record["release"] = digest
    for cmd in record["commands"]:
        insist(cmd["exit"] == 0 and filehash(root/(cmd["label"]+".log")) == cmd["sha256"], "baseline log mismatch")
    sql, state, _ = verify_run(root/"controls", record)
    insist(sql == BASE_SQL and state == "CURRENT", "baseline control evidence mismatch")
    return record


def require_positive(observed):
    insist(observed==dict(rows=[["charge",17],["audit",17]],postings=[["A'lice",-17],["Bob",17]]),
           "wrong committed transfer or audit")


def differences(pins):
    return [n for n,d in pins.items() if not (PROJECT/n).is_file() or filehash(PROJECT/n)!=d]


def run_case(source, root):
    sys.path.insert(0,str(PROJECT/"runtime"))
    from validate_adapters import Scenario
    import applications as app
    from records import read
    with patch.dict(app.IMPLEMENTATION,sql=source):
        scenario=Scenario(root,False)
        prepared=scenario.rt.prepare(read(scenario.requests["sql-accept"]))
        insist(prepared["decision"]=="allowed","control did not have authority")
        collected=[]
        check=app.check_rows
        def observe(key,intent,rows,phase):
            collected.append(dict(phase=phase,key=key,intent=intent,rows=[dict(r) for r in rows]))
            return check(key,intent,rows,phase)
        try:
            with patch.object(app,"check_rows",observe):
                receipt=scenario.run("sql","accept")
            decision=receipt["decision"]
        except ValueError as error:
            if str(error)!="candidate differs from Lean model": raise
            decision=str(error)
        sample=collected[0]
        wire=dict(id=sample["key"],intent=sample["intent"],rows=[app.model_row(r) for r in sample["rows"]])
        check_process=subprocess.run([str(app.CHECKER)],input=json.dumps(wire).encode(),capture_output=True,
                                     check=True,timeout=30)
        checker_result=json.loads(check_process.stdout)
        insist(checker_result is (decision=="allowed"),"independent checker verdict disagrees")
        return dict(prepared=prepared,decision=decision,observations=collected,checkerExit=check_process.returncode,
                    checkerResult=checker_result,store=query_store(scenario.db))


def verify_case(case, root, implementation):
    identity=json.loads((root/"sql.json").read_bytes())
    insist(identity["implementation"]==implementation and identity["transfer"]=={"payer":"A'lice","payee":"Bob","units":17},
           "fixture manifest mismatch")
    insist(case["store"]==query_store(root/"service.sqlite") and case["prepared"]["decision"]=="allowed",
           "stored observations differ")
    with closing(sqlite3.connect((root/"service.sqlite").resolve().as_uri()+"?mode=ro",uri=True)) as db:
        job=db.execute("SELECT envelope,decision,final FROM jobs WHERE tenant=? AND id=?",PARAMS).fetchone()
        insist(job and json.loads(job[0])==json.loads((root/"sql-accept.json").read_bytes()) and
               job[1]=="allowed" and (job[2] is not None)==(case["decision"]=="allowed"),
               "prepared attempt or finalization does not match")
    insist(case["checkerExit"]==0 and case["checkerResult"] is (case["decision"]=="allowed"),
           "missing checker verdict")
    observed=case["observations"]
    insist(observed and observed[0]["phase"]=="candidate","missing candidate observation")
    key=observed[0]["key"]
    insist((key["tenant"],key["attempt"])==PARAMS and key["subject"]=="sql-example" and
           key["artifact"]==filehash(root/"sql.json"),"candidate identity mismatch")
    for sample in observed:
        insist(sample["key"]==key and sample["intent"]["units"]==17 and
               all(all(r[k]==v for k,v in key.items()) for r in sample["rows"]),"wrong observed attempt")
    amounts=[[r["effect"],r["units"]] for r in observed[0]["rows"]]
    if case["decision"]=="allowed":
        insist([s["phase"] for s in observed]==["candidate","live rows"] and
               observed[1]["rows"]==observed[0]["rows"] and amounts==[["charge",17],["audit",17]],
               "wrong accepted rows")
        require_positive(case["store"])
    else:
        insist(case["decision"]=="candidate differs from Lean model" and
               len(observed)==1 and case["store"]==dict(rows=[],postings=[]),"incorrect rejection")
    return amounts


def mutant_bytes(data):
    insist(data.count(OLD.encode())==1,"SQL fixture needs a reviewed charge mutation for this statement shape")
    return data.replace(OLD.encode(),NEW.encode())


def verify_run(root, release):
    r=json.loads((root/"result.json").read_bytes())
    insist(r["release"]==release["release"] and r["sql"]==filehash(root/"candidate.sql"),"replay provenance mismatch")
    measured=verify_case(r["positive"],root/"positive",r["sql"])
    if r["positive"]["decision"]!="allowed":
        return r["sql"],"FAILED",measured
    insist((root/"control.sql").read_bytes()==mutant_bytes((root/"candidate.sql").read_bytes()),"wrong mutation")
    amounts=verify_case(r["negative"],root/"negative",filehash(root/"control.sql"))
    insist(amounts==[["charge",18],["audit",17]] and r["negative"]["decision"]=="candidate differs from Lean model",
           "negative control did not demonstrate the mismatch")
    return r["sql"],"CURRENT",measured


def replay(sql,out,release):
    insist(not differences(release["proof"]) and not differences(release["runtime"]),
           "supporting proof or runtime changed; rebuild and validate the full project")
    out.mkdir(parents=True,exist_ok=False)
    data=sql.read_bytes()
    src=out/"candidate.sql"
    src.write_bytes(data)
    report=dict(release=release["release"],sql=sha(data),positive=run_case(src,out/"positive"))
    if report["positive"]["decision"]=="allowed":
        control=out/"control.sql"
        control.write_bytes(mutant_bytes(data))
        report["negative"]=run_case(control,out/"negative")
    save(out/"result.json",report)
    _,state,_=verify_run(out,release)
    print(state,out/"result.json")
    return 0 if state=="CURRENT" else 1


def status(sql,run,release):
    changed_proof=differences(release["proof"])
    changed_runtime=differences(release["runtime"])
    current=filehash(sql)
    state="CURRENT" if current==release["sql"] else "STALE"
    evidence="local baseline controls"
    if run is not None:
        measured,verdict,_=verify_run(run,release)
        if current==measured:
            state,evidence=verdict,str(run/"result.json")
    if changed_proof or changed_runtime:
        state="STALE"
    return dict(property=PROPERTY,theorem=GATE,proofEvidence="STALE" if changed_proof else "CURRENT",
                baselineSQL=release["sql"],candidateSQL=current,adapterEvidence=state,basis=evidence,
                changedSupport=changed_proof+changed_runtime,
                authority="Each replay issues fresh signed fixture grants.")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    sub = p.add_subparsers(dest="action", required=True)
    init = sub.add_parser("init")
    init.add_argument("--out", type=Path, required=True)
    for action in ("status", "replay"):
        cmd = sub.add_parser(action)
        cmd.add_argument("--baseline", type=Path, required=True)
        cmd.add_argument("--sql", type=Path, required=True)
        if action == "status":
            cmd.add_argument("--run", type=Path)
        else:
            cmd.add_argument("--out", type=Path, required=True)
    args = p.parse_args()
    if args.action == "init":
        initialize(args.out.resolve())
        return 0
    release = load_baseline(args.baseline.resolve())
    if args.action == "replay":
        return replay(args.sql.resolve(), args.out.resolve(), release)
    print(json.dumps(status(args.sql.resolve(), args.run, release), indent=2))
    return 0


if __name__=="__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError, KeyError, sqlite3.Error, subprocess.CalledProcessError) as error:
        sys.exit("Unable to establish evidence: "+str(error))
