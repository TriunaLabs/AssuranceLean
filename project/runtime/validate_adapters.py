"""End-to-end v0.14 controls using signed inputs, actual writers and independent observations."""
import argparse
from contextlib import closing, contextmanager
import hashlib
from importlib.util import module_from_spec, spec_from_file_location
import json
from pathlib import Path
import shutil
import sqlite3
import subprocess
import sys
import tempfile
import time
from unittest.mock import patch
from urllib.error import HTTPError
from urllib.request import urlopen
from urllib.parse import quote
from securesystemslib.dsse import Envelope
from securesystemslib.signer import CryptoSigner

import applications as app
import documents as docs
from records import digest, encode, require, read, write
from build import build

NAMES = ("csharp","rust","sql","infrastructure")

def sign(key, media, payload):
    env = Envelope(encode(payload),media,{})
    env.sign(key)
    return env.to_dict()

def records(db, sql, args=()):
    with closing(sqlite3.connect(db.resolve().as_uri()+"?mode=ro",uri=True)) as conn:
        conn.row_factory = sqlite3.Row
        return [dict(row) for row in conn.execute(sql,args)]

@contextmanager
def live_site(db):
    proc = subprocess.Popen([sys.executable,"-B",str(app.ADAPTERS/"serve.py"),str(db),"0"],
                            stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True)
    try:
        port = int(proc.stdout.readline())
        def get(tenant, name):
            url = f"http://127.0.0.1:{port}/sites/{quote(tenant,safe='')}/{quote(name,safe='')}"
            try:
                with urlopen(url,timeout=10) as r:
                    return dict(status=r.status,body=r.read().decode("utf-8"))
            except HTTPError as error:
                status = error.code
                error.close()
                return dict(status=status)
        yield get
    finally:
        proc.terminate()
        proc.communicate(timeout=15)

class Scenario:
    def __init__(self, root, native_cli, environment="local"):
        root.mkdir()
        self.root, self.db, self.cli = root, root/"service.sqlite", native_cli
        self.keys = {role:CryptoSigner.generate_ed25519() for role in ("authority","ci","issuer","service")}
        self.roots = {"keys":{r:dict(id=k.public_key.keyid,key=k.public_key.to_dict()) for r,k in self.keys.items()}}
        write(root/"roots.json",self.roots)
        self.rt = app.ApplicationRuntime(self.db,self.roots)
        self.requests = {}
        self.data = {}
        self.commands = []
        self.call("init")
        now = int(time.time())
        window = dict(start=now-5,expiry=now+7200)
        head = dict(tenant="demo",policy=self.rt.policy,state="approved",revision=1,previous=None,
                    window=window,revoked=[],grants={},evidence={})
        for adapter in NAMES:
            payment = adapter in ("csharp","sql")
            op = "payment" if payment else "deployment"
            subject = adapter+"-example"
            manifest = dict(adapter=adapter,implementation=self.rt.assets[adapter])
            body = "Release "+adapter+"\r\n" + chr(0x2603) + "\n"
            payer, payee, units = "A'lice","Bob",17
            if payment:
                manifest["transfer"] = dict(payer=payer,payee=payee,units=units)
            elif adapter == "rust":
                manifest["content"] = body
            else:
                manifest["resource"] = dict(apiVersion="assurance.local/v1",kind="StaticRoute",
                      metadata=dict(name=subject,tenant="demo"),spec=dict(content=body))
            artifact = root/(adapter+".json")
            write(artifact,manifest)
            scope = dict(tenant="demo",state=head["state"],policy=head["policy"],artifact=app.file_hash(artifact))
            target = dict(scope=scope,subject=subject,worker="local-service",environment=environment)
            claim = dict(id=adapter,scope=scope,window=window,suite="release",passed=True)
            ci = dict(_type="https://in-toto.io/Statement/v1",predicateType=docs.PREDICATE,predicate=claim,
                      subject=[dict(name=subject,digest=dict(sha256=scope["artifact"]))])
            head["evidence"][adapter]=sign(self.keys["ci"],docs.CI,ci)
            for suffix,effects in (("accept",["charge","audit"] if payment else ["rollout"]),
                                   ("deny",["charge"] if payment else [])):
                attempt = adapter+"-"+suffix
                grant = dict(id=attempt,target=target,window=window,effects=effects)
                head["grants"][attempt]=sign(self.keys["issuer"],docs.GRANT,grant)
                req = dict(id=attempt,target=target,operation=op,grant=attempt,ci=adapter,encrypted=True,authorized=True)
                path = root/(attempt+".json")
                write(path,sign(self.keys["service"],docs.REQUEST,req))
                self.requests[attempt]=path
            self.data[adapter]=(artifact,subject,body)
        self.head=sign(self.keys["authority"],docs.HEAD,head)
        write(root/"head.json",self.head)
        self.call("publish",root/"head.json")

    def call(self, action, *paths):
        if not self.cli:
            if action == "init": return self.rt.initialize()
            if action == "publish": return self.rt.publish(read(paths[0]))
            return self.rt.execute(read(paths[0]),paths[1])
        cmd=[sys.executable,"-B",str(app.PROJECT/"runtime/app_service.py"),str(self.db),
             str(self.root/"roots.json"),action,*map(str,paths)]
        p=subprocess.run(cmd,capture_output=True,text=True,encoding="utf8",timeout=90)
        self.commands.append(dict(action=action,inputs=[p.name for p in paths],exit=p.returncode))
        require(p.returncode==0,p.stderr)
        return json.loads(p.stdout) if p.stdout.strip() else None

    def run(self,adapter,verdict):
        return self.call("execute",self.requests[adapter+"-"+verdict],self.data[adapter][0])

    def rows(self, adapter):
        return records(self.db,"SELECT * FROM application_events WHERE subject=? ORDER BY rowid",
                       (self.data[adapter][1],))

def genuine(root):
    s = Scenario(root,True)
    results = {}
    with live_site(s.db) as get:
        for name in NAMES:
            artifact,subject,body = s.data[name]
            denied=s.run(name,"deny")
            require(denied["decision"]=="guard denied" and not denied["effects"] and s.rows(name)==[],
                    "denied input changed application state")
            absent=get("demo",subject)
            require(absent==dict(status=404),"unexpected public route")
            accepted=s.run(name,"accept")
            rows=s.rows(name)
            require(s.run(name,"accept")==accepted and s.rows(name)==rows,"redelivery duplicated effects")
            expected=["charge","audit"] if name in ("csharp","sql") else ["rollout"]
            require([r["effect"] for r in rows]==expected and [r["effect"] for r in accepted["effects"]]==expected,
                    "physical or receipt order mismatch")
            for r in rows:
                require((r["tenant"],r["subject"],r["attempt"],r["artifact"])==
                        ("demo",subject,name+"-accept",app.file_hash(artifact)),"wrong physical binding")
            report=dict(denied=denied,accepted=accepted,rows=rows,redelivery="identical",before=absent)
            if expected[0]=="charge":
                balances=records(s.db,"SELECT account,delta FROM ledger_entries WHERE subject=? ORDER BY delta",(subject,))
                require(balances==[dict(account="A'lice",delta=-17),dict(account="Bob",delta=17)],"wrong ledger postings")
                require(all((r["payer"],r["payee"],r["units"])==("A'lice","Bob",17) for r in rows),"wrong audit")
                report["postings"]=balances
            else:
                response=get("demo",subject)
                require(response==dict(status=200,body=body) and get("other",subject)==dict(status=404),"wrong HTTP effect")
                report["after"]=response
            results[name]=report
    require(records(s.db,"PRAGMA foreign_key_check")==[],"foreign key violations")
    require(records(s.db,"PRAGMA integrity_check")==[{"integrity_check":"ok"}],"invalid store")
    write(root/"commands.json",s.commands)
    return results

def changed(path, old, new):
    source=path.read_text(encoding="utf-8-sig")
    require(source.count(old)==1,"ambiguous mutation "+str(path))
    path.write_text(source.replace(old,new),encoding="utf-8")

def mutants(root):
    with tempfile.TemporaryDirectory() as tmp:
        src=Path(tmp)/"src"
        src.mkdir()
        for filename in ("Payment.cs","payment.sql","site.rs","local_site.py"):
            shutil.copy(app.ADAPTERS/filename,src/filename)
        changed(src/"Payment.cs",'Exec(db, "INSERT INTO events VALUES (" + identity + ",\'audit\'," + details + ")");',
                '// Mutant omits the audit.')
        changed(src/"payment.sql","'charge',:payer,:payee,:units","'charge',:payer,:payee,:units+1")
        changed(src/"site.rs",'body.as_bytes()', 'format!("{} obsolete",body).as_bytes()')
        changed(src/"local_site.py",'identity["name"]','identity["name"] + "-other"')
        build(src,Path(tmp)/"bin")
        mapping={"csharp":Path(tmp)/"bin/payment-csharp.exe","rust":Path(tmp)/"bin/site-rust.exe",
                 "sql":src/"payment.sql","infrastructure":src/"local_site.py"}
        spec=spec_from_file_location("mutated_provider",mapping["infrastructure"])
        provider=module_from_spec(spec)
        spec.loader.exec_module(provider)
        with patch.object(app,"IMPLEMENTATION",mapping),patch.object(app,"local_site",provider):
            s=Scenario(root,False)
            results={}
            for name in NAMES:
                req=read(s.requests[name+"-accept"])
                require(s.rt.prepare(req)["decision"]=="allowed","mutation control lacked authority")
                sample={}
                original=app.check_rows
                def observe(key, intent, rows, phase):
                    sample.update(id=key,intent=intent,rows=rows,phase=phase)
                    return original(key,intent,rows,phase)
                try:
                    with patch.object(app,"check_rows",observe):
                        s.run(name,"accept")
                except ValueError as e:
                    require(str(e)=="candidate differs from Lean model",str(e))
                    results[name]=dict(verdict="rejected",error=str(e),implementation=s.rt.assets[name],
                                       observed=sample)
                else:
                    raise AssertionError(name+" mutant committed")
                require(not s.rows(name),"mutant affected live state")
            for table in ("application_events","charges","audits","rollouts"):
                require(records(s.db,"SELECT count(*) AS n FROM "+table)==[dict(n=0)],"extra durable effects")
            return results

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("output",type=Path)
    out=parser.parse_args().output.resolve()
    out.mkdir(parents=True,exist_ok=False)
    report={"positiveAndDenied":genuine(out/"genuine"),"weakenedImplementations":mutants(out/"mutants")}
    write(out/"verdicts.json",report)
    for name in NAMES:
        print(name,"authorized PASS, denied PASS, redelivery PASS, implementation mutation REJECTED",flush=True)

if __name__=="__main__":
    main()
