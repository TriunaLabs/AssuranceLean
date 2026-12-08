"""Recreate the one-property experiment in a fresh directory."""
import json
from pathlib import Path
import sys
import ledger


def run(out):
    out.mkdir(parents=True,exist_ok=False)
    ledger.initialize(out/"baseline")
    release=ledger.load_baseline(out/"baseline")
    original=ledger.PROJECT/"adapters/payment.sql"
    data=original.read_bytes()
    ledger.insist(ledger.sha(data)==release["sql"],"unexpected baseline SQL")
    edit=b"'audit',:payer,:payee,:units"
    ledger.insist(data.count(edit)==1,"unexpected SQL fixture")
    candidate=out/"payment.sql"
    candidate.write_bytes(data.replace(edit,b"'audit',:payer,:payee,CAST(:units AS INTEGER)"))
    faulty=out/"incorrect.sql"
    faulty.write_bytes(ledger.mutant_bytes(data))

    def record(name,path,run=None):
        row=ledger.status(path.resolve(),run,release)
        ledger.save(out/(name+".json"),row)
        return [row["proofEvidence"],row["adapterEvidence"]]

    states={}
    states["baseline"]=record("baseline",original)
    states["changed"]=record("changed",candidate)
    good=out/"new-sql-run"
    ledger.insist(ledger.replay(candidate,good,release)==0,"expected conforming SQL")
    states["refreshed"]=record("refreshed",candidate,good)
    states["other-bytes"]=record("other-bytes",faulty,good)
    bad=out/"faulty-sql-run"
    ledger.insist(ledger.replay(faulty,bad,release)==1,"faulty SQL unexpectedly qualified")
    states["failed"]=record("failed",faulty,bad)
    expected={"baseline":"CURRENT","changed":"STALE","refreshed":"CURRENT","other-bytes":"STALE","failed":"FAILED"}
    ledger.insist(all(states[n]==["CURRENT",v] for n,v in expected.items()),"unexpected ledger state")
    ledger.insist(ledger.filehash(original)==release["sql"],
                  "frozen inputs changed")
    ledger.save(out/"summary.json",dict(verdict="PASS",states=states,release=release["release"],
                                       query=ledger.QUERY,parameters=ledger.PARAMS))
    print(json.dumps(states))


if __name__=="__main__":
    run(Path(sys.argv[1]).resolve())
