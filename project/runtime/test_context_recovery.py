"""Same-scope recovery in a fresh Python interpreter with no inherited broker or vault."""
from dataclasses import asdict
import json
import os
from pathlib import Path
import sqlite3
import subprocess
import sys
from tempfile import TemporaryDirectory

from context_broker import Broker, REUSE
from continuation import Environment, Session, pin
from demo_revalidation import sign
from guarded_review import Context, Policy
from records import encode, require
import test_selective
from test_arguments import Study
from test_context_broker import Scenario, STEPS, PHASES


def restart():
    args = json.loads(sys.stdin.buffer.read())
    f = Study()
    f.setup_profile(args["profile"])
    f.policy = test_selective.fixture_policy(f,Path(args["source"]))
    f.clock, f.roots = args["clock"], args["roots"]
    f.db = sqlite3.connect(args["database"])
    try:
        f.ledger = f.open()
        env = Environment(lambda:args["environment"],args["owner"])
        policy = Policy(**args["policy"])
        worker = Session(f.ledger,policy,args["sessionRoots"],Context(f.ledger.scope,policy.worker),env)
        if args["crash"]:
            record = worker._record
            def interrupt(*a,**kw):
                record(*a,**kw)
                require(kw["phase"]=="accepted", "unexpected crash phase")
                os._exit(73)  # Test child only. SQLite must roll back the uncommitted result.
            worker._record = interrupt
        results = []
        for job in args["jobs"]:
            broker = Broker(worker,lambda:job["live"])
            try:
                result = broker.step(encode(job["grant"]),job["step"])
            except ValueError as ex:
                if str(ex)!="spent or changed permit":
                    raise
                results.append("spent")
            else:
                require(result["action"]=="hold","external result")
                results.append(result["phase"])
        print(json.dumps(results))
    finally:
        f.db.close()
        f.doCleanups()


def child(case, jobs, crash=False):
    f,s = case.f,case.worker
    # Only public roots, synthetic live observations and signed permits cross the process boundary.
    data = dict(profile=f.name,source=str(test_selective.SOURCE),clock=f.clock,roots=f.roots,
                database=case.db_path,environment=case.env,owner=s.environment.accepted,
                policy=asdict(s.policy),sessionRoots=s.roots,jobs=jobs,crash=crash)
    proc = subprocess.run([sys.executable,"-B",__file__,"--restart"],input=encode(data),
                          capture_output=True,timeout=600)
    require(proc.returncode == (73 if crash else 0),proc.stderr.decode(errors="replace"))
    if not crash:
        return json.loads(proc.stdout)


def prepare(case,name,backup,count=3):
    f = case.f
    sources = dict(case.live["sources"])
    if backup:
        for role in ("patient-result",) if f.name=="research" else ("execution","observation"):
            sources[role] = pin(f.backup.wire())
    live = dict(case.live,sources=sources,runtime=dict(case.live["runtime"]),head=f.ledger.checkpoint()["head"])
    broker = Broker(case.worker,lambda:live)
    permit = case.sign_doc(broker.proposal(name,16,recoverable=True),"authority",REUSE)
    for cmd,phase in zip(STEPS[:count],PHASES[:count],strict=True):
        case.assertEqual(broker.step(permit,cmd)["phase"],phase)
    return broker,dict(grant=json.loads(permit),live=live,step=STEPS[count])


def trial(case,profile,db,invoice):
    case.start(profile,db,invoice)
    f = case.f
    # Two independent routes to one target in the very same continuation.
    _,direct = prepare(case,"direct",False)
    _,alternate = prepare(case,"alternate",True)
    running,control = prepare(case,"hot",True)
    _,pre = prepare(case,"built",True,1)
    _,restored = prepare(case,"restored",True,2)
    _,stale = prepare(case,"changed-runtime",True,1)
    stale["live"]["runtime"]["runner"] = pin("changed")
    case.assertNotEqual(stale["live"]["runtime"],alternate["live"]["runtime"])
    _,shared = prepare(case,"shared",True)
    message = "Corrected patient result" if profile=="research" else "Withdrawn execution observation"
    f.clock = 11
    f.ledger.append(sign(f.keys,"challenge","change",f.primary,11,expiry=20,reason=message))
    # The child has to publish this outstanding change itself after reopening SQLite.
    head = f.ledger.checkpoint()["head"]
    jobs = [direct,alternate,control,pre,restored,stale,shared]
    for j in jobs:
        j["live"]["head"] = head
    case.assertTrue(f.ledger.monitor.latest()["pending"])
    child(case,[alternate],crash=True)
    case.assertFalse(any(e.get("phase")=="accepted" for e in case.worker._load()))
    recovered = child(case,[direct,alternate,pre,restored,stale])
    case.assertEqual(recovered,["quarantined","accepted","restored","running","quarantined"])
    hot = running.step(encode(control["grant"]),"finish")
    case.assertEqual(hot["phase"],recovered[1])
    case.assertEqual(child(case,[direct,alternate]),["spent","spent"])
    case.assertTrue(f.ledger.monitor.latest()["ready"][f.target])
    case.assertEqual(child(case,[dict(pre,step="dispatch"),dict(restored,step="finish")]),
                     ["running","accepted"])
    # Shared parent premise. All remaining work on the same continuation must stop.
    f.ledger.append(sign(f.keys,"challenge","common",f.mapping,11,expiry=12,reason="Mapping disputed"))
    shared["live"]["head"] = f.ledger.checkpoint()["head"]
    case.assertEqual(child(case,[shared]),["quarantined"])
    f.clock = 12
    f.ledger.monitor.enable()
    # A new acceptance starts after the common challenge. Test the reverse direction
    # on a separate clean ledger below, where both routes are initially usable.
    case.assertEqual(case.rows(),0)
    return dict(change=message,primary=recovered[0],backup=recovered[1],uninterrupted=hot["phase"],
                afterBuild=recovered[2],afterRestore=recovered[3],runtimeDrift=recovered[4],
                beforeCommitCrash="rolled back",afterCommitRetry="spent",sharedParent="quarantined")


def transitive(case,profile,db,invoice):
    case.start(profile,db,invoice)
    f = case.f
    _,primary = prepare(case,"primary",False)
    _,backup = prepare(case,"backup",True)
    # Confirmation is a mandatory parent-route input, absent from the exhibit map.
    case.assertNotIn(pin(f.confirm.wire()),backup["live"]["sources"].values())
    f.clock = 11
    f.ledger.append(sign(f.keys,"challenge","expired",f.confirm,11,expiry=12,reason="Reconciliation disputed"))
    f.clock = 13
    for job in [primary,backup]:
        job["live"]["head"] = f.ledger.checkpoint()["head"]
    results = child(case,[primary,backup])
    case.assertEqual(results,["accepted","quarantined"])
    case.assertTrue(f.ledger.monitor.latest()["ready"][f.target])
    return dict(primary=results[0],backup=results[1],challengeExpiredBeforeRestart=True)


def main(source,out):
    test_selective.SOURCE = source.resolve()
    invoice = None  # Exercise the base continuation without the separate invoice extension.
    results = {}
    with TemporaryDirectory() as folder:
        for profile in ("research","prior-use"):
            results[profile] = {}
            for fn in (trial,transitive):
                case = Scenario()
                try:
                    db = str(Path(folder)/(profile+fn.__name__+".sqlite"))
                    results[profile][fn.__name__] = fn(case,profile,db,invoice)
                    print(profile,fn.__name__,"passed",flush=True)
                finally:
                    case.doCleanups()
    out.write_bytes((json.dumps(results,indent=2)+"\n").encode())


if __name__=="__main__":
    if sys.argv[1]=="--restart":
        restart()
    else:
        main(Path(sys.argv[1]),Path(sys.argv[2]))
