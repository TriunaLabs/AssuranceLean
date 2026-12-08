"""Race two independent publishers of the same checked contribution."""
from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack, closing
from pathlib import Path
from threading import Barrier
import argparse
import json
from workflow import Workflow, NS

def run(root):
    root.mkdir(exist_ok=False,parents=True)
    store=root/"shared.sqlite"
    with ExitStack() as stack:
        writers=[]
        for i in range(2):
            s=Workflow(store)
            stack.callback(s.close)
            writers.append(s)
        goal=writers[0].goal("AgentGoals.ScopedPermit")
        submission=dict(goal=goal["name"],pin=goal["pin"],name="published_scope",
                        recipe=[dict(op="apply",rules=["AssuranceLib.scoped_authority"])])
        barrier=Barrier(2)
        def submit(writer):
            barrier.wait(timeout=60)
            return writer.execute("contribute",submission)
        with ThreadPoolExecutor(max_workers=2) as pool:
            replies=list(pool.map(submit,writers))
        if sorted(r["verdict"] for r in replies)!=["already-published","published"]:
            raise ValueError(replies)
        if replies[0]["revision"]!=replies[1]["revision"]:
            raise ValueError("publishers disagree on revision")
        with closing(writers[0].connect()) as db:
            count=db.execute("SELECT count(*) FROM proofs WHERE context=?",(writers[0].context,)).fetchone()[0]
        if count!=1:
            raise ValueError("duplicate publication")
        answer=writers[1].execute("check",dict(goal=goal["name"],pin=goal["pin"],
                               recipe=[dict(op="apply",rules=[NS+"published_scope"])]))
        if answer["verdict"]!="checked" or NS+"published_scope" not in answer["usedRules"]:
            raise ValueError("published rule not usable")
        (root/"result.json").write_text(json.dumps(dict(replies=replies,rows=count,downstream=answer),
                                                     ensure_ascii=True,indent=2),encoding="utf8")
        print("PASS two simultaneous publishers, one row, identical revision, verified downstream reuse")

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("output",type=Path)
    run(p.parse_args().output.resolve())
