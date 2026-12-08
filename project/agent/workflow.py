"""Local JSON interface for checked proof discovery, instantiation, repair and publication."""
import argparse
from contextlib import closing
import hashlib
import json
import os
from pathlib import Path
import re
import sqlite3
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
MODULE = "AssuranceAgentContributions"
NS = "AssuranceLib.Agent."
IDENT = re.compile(r"[A-Za-z][A-Za-z0-9_]*")
QUALIFIED = re.compile(r"[A-Za-z][A-Za-z0-9_]*(\.[A-Za-z][A-Za-z0-9_]*)*")
AXIOMS = {"propext","Classical.choice","Quot.sound"}


class WorkflowError(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise WorkflowError(message)


def packed(obj):
    return json.dumps(obj,sort_keys=True,separators=(",",":"),ensure_ascii=True)


def digest(obj):
    return hashlib.sha256(packed(obj).encode()).hexdigest()


def load_json(path):
    return json.loads(path.read_bytes())


def process(args,cwd,env=None):
    p=subprocess.run(args,cwd=cwd,env=env,capture_output=True,encoding="utf-8",errors="replace",timeout=240)
    return p.returncode,p.stdout+p.stderr


def mandatory(args,cwd,env=None):
    code,log=process(args,cwd,env)
    require(code==0,log[-5000:])
    return log


def context_id(version):
    paths=[ROOT/"lakefile.lean",ROOT/"lean-toolchain",ROOT/"lake-manifest.json",ROOT/"agent/goals.json",
           ROOT/"AssuranceLib/review.json",ROOT/"AssuranceLib.lean"]
    for directory in ("AssuranceLib","AssuranceLean","AssuranceAgent"):
        paths.extend(sorted((ROOT/directory).glob("**/*.lean")))
    return digest([version,[(p.relative_to(ROOT).as_posix(),hashlib.sha256(p.read_bytes()).hexdigest()) for p in paths]])


def recipe(steps,known):
    require(isinstance(steps,list) and 0<len(steps)<=12,"expected 1 to 12 recipe steps")
    rendered=[]
    for step in steps:
        require(isinstance(step,dict),"invalid step")
        op=step.get("op")
        require(isinstance(op,str),"invalid proof operation")
        plain={"symm":"symm","constructor":"constructor","assumption":"assumption",
               "rfl":"rfl","legacy":"assurance_prove"}
        if op in plain:
            require(set(step)=={"op"},"unexpected step fields")
            rendered.append(plain[op])
            continue
        require(op in ("apply","rewrite") and set(step)=={"op","rules"},"unknown proof operation")
        rules=step["rules"]
        require(isinstance(rules,list) and 0<len(rules)<=32,"expected 1 to 32 rule names")
        for name in rules:
            require(isinstance(name,str) and QUALIFIED.fullmatch(name) and name in known,
                    "unknown registered rule: "+str(name))
        if op=="apply":
            rendered.append("solve_by_elim (maxDepth := 8) (exfalso := false) (constructor := false) only "
                            +"["+ ", ".join(["*",*rules])+"]")
        else:
            rendered.append("simp (disch := assumption) only ["+", ".join(rules)+"]")
    return "; ".join(rendered)


def declaration(name,goal,strategies,tagged=False):
    require(QUALIFIED.fullmatch(name) and QUALIFIED.fullmatch(goal),"invalid declaration")
    marker = "/-- Checked contribution for "+goal+". -/\n@[assurance_rule] " if tagged else ""
    trials="\n".join(f"  | agent_trial {i} ({body})" for i,body in enumerate(strategies))
    # Generated domain lists deliberately include alternative simplification rules.
    return f"set_option linter.unusedSimpArgs false in\n{marker}theorem {name} : {goal} := by\n  unfold {goal}\n  intros\n  first\n{trials}\n#agent_receipt {name} against {goal}\n"


class Workflow:
    def __init__(self,store):
        mandatory(["lake","build","AssuranceAgent"],ROOT)
        probe="import os,json,shutil;print(json.dumps([os.environ['LEAN_PATH'],shutil.which('lean'),shutil.which('leanchecker')]))"
        self.libpath,self.lean,self.checker=json.loads(mandatory(["lake","env",sys.executable,"-c",probe],ROOT))
        require(self.lean and self.checker,"Lean and leanchecker are required")
        self.version=mandatory([self.lean,"--version"],ROOT).strip()
        require("version 4.35.0," in self.version,"expected Lean 4.35.0")
        self.context=context_id(self.version)
        self.goals=load_json(ROOT/"agent/goals.json")
        self.review=load_json(ROOT/"AssuranceLib/review.json")
        for goal in self.goals:
            require(QUALIFIED.fullmatch(goal),"invalid goal name")
        self.store=Path(store).resolve()
        self.store.parent.mkdir(parents=True,exist_ok=True)
        with closing(self.connect()) as db:
            db.execute("CREATE TABLE IF NOT EXISTS proofs(context TEXT NOT NULL,name TEXT COLLATE NOCASE NOT NULL,"
                       "goal TEXT NOT NULL,recipe TEXT NOT NULL,receipt TEXT NOT NULL,PRIMARY KEY(context,name))")
        self.temp=TemporaryDirectory()
        self.dir=Path(self.temp.name)
        self.env=dict(os.environ,LEAN_PATH=str(self.dir)+os.pathsep+self.libpath)
        self.rev=None
        self.metrics={"leanElaborations":0,"kernelReplays":0,"proofBodyTrials":0}
        self.snapshot()

    def connect(self):
        return sqlite3.connect(self.store,isolation_level=None,timeout=240)

    def close(self):
        self.temp.cleanup()

    def rows(self,db):
        return [(name,goal,json.loads(proof)) for name,goal,proof in db.execute(
            "SELECT name,goal,recipe FROM proofs WHERE context=? ORDER BY rowid",(self.context,))]

    def compile(self,module,source):
        path=self.dir.joinpath(*module.split(".")).with_suffix(".lean")
        path.parent.mkdir(parents=True,exist_ok=True)
        path.write_text(source,encoding="utf-8")
        self.metrics["leanElaborations"]+=1
        code,log=process([self.lean,"--root",str(self.dir),"-o",str(path.with_suffix(".olean")),str(path)],
                         self.dir,self.env)
        events=[json.loads(line[6:]) for line in log.splitlines() if line.startswith("AGENT ")]
        self.metrics["proofBodyTrials"]+=sum("trial" in e for e in events)
        if code==0:
            mandatory([self.checker,module],self.dir,self.env)
            self.metrics["kernelReplays"]+=1
        return code,log,events

    def snapshot(self,entries=None):
        if entries is None:
            with closing(self.connect()) as db:
                entries=self.rows(db)
        revision=digest([self.context,entries])
        if revision==self.rev:
            return
        known=dict(self.review)
        chunks=["import AssuranceAgent.Check\nimport AssuranceAgent.Goals\nset_option warningAsError true\n"]
        for name,goal,proof in entries:
            require(goal in self.goals and IDENT.fullmatch(name),"invalid stored contribution")
            full=NS+name
            chunks.append(declaration(full,goal,[recipe(proof,known)],True))
            known[full]=dict(domain=self.goals[goal]["domain"],operationalPremises=self.goals[goal]["operationalPremises"],
                             reviewFinding="Checked against "+goal+" by elaboration, dependency audit and kernel replay.")
        source="\n".join(chunks)
        inspect="\n".join("#agent_goal "+g for g in self.goals)+"\n#assurance_catalog\n"
        code,log,events=self.compile(MODULE,source+inspect)
        if code:
            diagnostics=[line for line in log.splitlines() if not line.startswith(("[{","AGENT "))]
            failures=[e["diagnostic"] for e in events if e.get("closed") is False]
            raise WorkflowError("catalog could not be checked: "+"\n".join(diagnostics+failures)[-3500:])
        catalog=json.loads(next(line for line in log.splitlines() if line.startswith("[{")))
        require({r["name"] for r in catalog}==set(known),"reviewed and registered rule sets differ")
        for row in catalog:
            require(set(row["axioms"])<=AXIOMS,"unexpected axiom in catalog")
            row.update(known[row["name"]])
        self.catalog={r["name"]:r for r in catalog}
        self.statements={e["goal"]:e["statement"] for e in events if "statement" in e}
        require(set(self.goals)==set(self.statements),"goal inventory mismatch")
        for name,goal,_ in entries:
            self.catalog[NS+name].update(obligation=goal,statement=self.statements[goal])
        self.registry_receipts={e["theorem"]:e for e in events if "theorem" in e}
        self.source=source
        self.rev=revision

    def goal(self,name):
        require(isinstance(name,str) and name in self.goals,"unknown obligation")
        return dict(name=name,**self.goals[name],statement=self.statements[name],
                    pin=digest([self.context,name,self.statements[name]]))

    def discover(self,query,domain=None):
        require(isinstance(query,str),"expected a query")
        words=set(re.findall("[a-z0-9]+",query.lower()))
        ranked=[]
        for name,row in self.catalog.items():
            if domain and row["domain"]!=domain:
                continue
            hay=" ".join(str(row[k]) for k in ("name","domain","type","usage","operationalPremises"))
            matched=sorted(words.intersection(re.findall("[a-z0-9]+",hay.lower())))
            if not domain and words and not matched:
                continue
            ranked.append(dict(**row,matched=matched))
        return sorted(ranked,key=lambda r:(-len(r["matched"]),r["name"]))

    def strategies(self,g):
        matches=self.discover(g["query"]+" "+g["statement"],g["domain"])
        rules=[r["name"] for r in matches[:32]]
        # Put checked contributions first within the matching domain. Lean checks applicability.
        rules.sort(key=lambda n:not n.startswith(NS))
        legacy=[{"op":"legacy"}]
        if not rules:
            return [legacy]
        use={"op":"apply","rules":rules}
        return [[use],legacy,[{"op":"rewrite","rules":rules}],[{"op":"symm"},use]]

    def prepare(self,request,repair=False,explicit=False):
        require(isinstance(request,dict),"expected a request object")
        goal=self.goal(request.get("goal"))
        require(request.get("pin")==goal["pin"],"obligation pin mismatch")
        require(set(request)<= {"goal","pin","recipe"},"unexpected request fields")
        given=request.get("recipe")
        require(not (repair or explicit) or given is not None,"expected a proof recipe")
        candidates=[]
        rejected=[]
        if given is not None:
            try:
                recipe(given,self.catalog)
                candidates.append(given)
            except WorkflowError as e:
                if not repair: raise
                rejected.append(dict(recipe=given,closed=False,diagnostic=str(e),stage="input"))
        if not explicit:
            for steps in self.strategies(goal):
                if steps not in candidates:
                    candidates.append(steps)
        return goal,candidates,rejected

    def result(self,prepared,events,code=0,log=""):
        goal,candidates,rejected=prepared
        trials=[dict(**e,recipe=candidates[e["trial"]],stage="lean") for e in events if "trial" in e]
        result=dict(goal=goal["name"],pin=goal["pin"],catalogRevision=self.rev,trials=rejected+trials)
        if code:
            return dict(**result,verdict="rejected",diagnostic=log[-3500:])
        receipt,=[e for e in events if "theorem" in e]
        winner,=[e for e in trials if e["closed"]]
        used=sorted(set(receipt["dependencies"]).intersection(self.catalog))
        return dict(**result,verdict="checked",recipe=winner["recipe"],usedRules=used,
                    receipt=receipt,kernelReplay=True)

    def prove(self,request,repair=False,explicit=False):
        self.snapshot()
        prepared=self.prepare(request,repair,explicit)
        goal,candidates,_=prepared
        source="import "+MODULE+"\nset_option warningAsError true\n"+declaration(
            "AgentRun.answer",goal["name"],[recipe(steps,self.catalog) for steps in candidates])
        code,log,events=self.compile("AgentRun",source)
        return self.result(prepared,events,code,log)

    def batch(self,requests):
        require(isinstance(requests,list) and 0<len(requests)<=64,"expected 1 to 64 requests")
        prepared=[self.prepare(r) for r in requests]
        source="import "+MODULE+"\nset_option warningAsError true\n"
        for i,(goal,candidates,_) in enumerate(prepared):
            source+=declaration("AgentBatch.proof"+str(i),goal["name"],
                                [recipe(steps,self.catalog) for steps in candidates])
        code,log,events=self.compile("AgentBatch",source)
        if code:
            return dict(verdict="rejected",diagnostic=log[-3500:])
        answers=[]
        chunk=[]
        for e in events:
            chunk.append(e)
            if "theorem" in e:
                answers.append(self.result(prepared[len(answers)],chunk))
                chunk=[]
        require(len(answers)==len(requests) and not chunk,"incomplete batch receipts")
        return dict(verdict="checked",answers=answers)

    def contribute(self,request):
        name=request.get("name")
        require(isinstance(name,str) and IDENT.fullmatch(name),"invalid contribution name")
        goal=self.goal(request.get("goal"))
        require(request.get("pin")==goal["pin"],"obligation pin mismatch")
        require(set(request)=={"name","goal","pin","recipe"},"unexpected contribution fields")
        proof=request["recipe"]
        with closing(self.connect()) as db:
            db.execute("BEGIN IMMEDIATE")
            try:
                rows=self.rows(db)
                self.snapshot(rows)
                existing=next((r for r in rows if r[0].lower()==name.lower()),None)
                if existing:
                    require(existing==(name,goal["name"],proof),"contribution name conflict")
                    db.commit()
                    return dict(verdict="already-published",name=NS+name,revision=self.rev)
                self.snapshot([*rows,(name,goal["name"],proof)])
                receipt=self.registry_receipts[NS+name]
                db.execute("INSERT INTO proofs VALUES(?,?,?,?,?)",(self.context,name,goal["name"],
                           packed(proof),packed(receipt)))
                db.commit()
                return dict(verdict="published",name=NS+name,revision=self.rev,receipt=receipt)
            except BaseException:
                db.rollback()
                self.rev=None
                raise

    def execute(self,action,data):
        self.snapshot()
        if action=="goals": return [self.goal(g) for g in sorted(self.goals)]
        if action=="discover": return self.discover(data.get("query",""),data.get("domain"))
        if action in ("solve","check","repair"):
            return self.prove(data,repair=action=="repair",explicit=action=="check")
        if action=="contribute": return self.contribute(data)
        if action=="batch": return self.batch(data.get("requests"))
        if action=="export": return dict(module=MODULE,revision=self.rev,source=self.source)
        raise WorkflowError("unknown action")


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--store",required=True,type=Path)
    parser.add_argument("action",choices=["goals","discover","solve","check","repair","contribute","export","batch"])
    parser.add_argument("--request",type=Path,help="JSON object; use - to read stdin")
    args=parser.parse_args()
    try:
        data=(json.load(sys.stdin) if str(args.request)=="-" else load_json(args.request)) if args.request else {}
        require(isinstance(data,dict),"expected a JSON object")
        service=Workflow(args.store)
        try:
            result=service.execute(args.action,data)
        finally:
            service.close()
        print(json.dumps(result,ensure_ascii=True,indent=2))
        return int(isinstance(result,dict) and result.get("verdict")=="rejected")
    except (WorkflowError,ValueError,OSError,sqlite3.Error,subprocess.SubprocessError) as e:
        print(json.dumps(dict(verdict="error",diagnostic=str(e)),ensure_ascii=True))
        return 2

if __name__=="__main__":
    sys.exit(main())
