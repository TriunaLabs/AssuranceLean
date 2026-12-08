"""Drive the public CLI in separate processes with fresh role keys and the real clock."""
import json
from pathlib import Path
import sqlite3
import subprocess
import sys
import time
from contextlib import closing
from securesystemslib.dsse import Envelope
from securesystemslib.signer import CryptoSigner
import documents as d
from records import digest, encode, write, require


def run(out):
    out.mkdir()
    artifact = out / "artifact.bin"
    artifact.write_bytes(b"AssuranceRuntime live demo artifact")
    keys = {r: CryptoSigner.generate_ed25519() for r in ("service","authority","ci","issuer")}
    roots = out / "roots.json"
    write(roots, {"keys":{r:dict(id=k.public_key.keyid,key=k.public_key.to_dict()) for r,k in keys.items()}})
    db = out / "service.sqlite"
    events = []
    def call(action, *paths):
        result = subprocess.run([sys.executable,"-B",str(Path(__file__).with_name("service.py")),
                                 str(db),str(roots),action,*map(str,paths)], capture_output=True, check=True)
        reply = json.loads(result.stdout) if result.stdout.strip() else None
        events.append(dict(action=action, inputs=[p.name for p in paths], reply=reply))
        return reply
    def sign(role,media,body):
        packet=Envelope(encode(body),media,{})
        packet.sign(keys[role])
        return packet.to_dict()
    now=int(time.time())
    duration=dict(start=now-30,expiry=now+1800)
    scope=dict(tenant="demo",artifact=digest(artifact.read_bytes()),state="approved",policy=d.POLICY)
    def target(subject):
        return dict(scope=scope,worker="release-bot",subject=subject,environment="local")
    grants={}
    requests={}
    for op,effects in [("deployment",["rollout"]),("payment",["charge","audit"])]:
        grants[op]=sign("issuer",d.GRANT,dict(id=op,target=target(op),window=duration,effects=effects))
        req=dict(id=op+"-1",target=target(op),operation=op,grant=op,ci="release",
                 authorized=True,encrypted=True)
        requests[op]=out/(op+".json")
        write(requests[op],sign("service",d.REQUEST,req))
    ci=sign("ci",d.CI,{"_type":"https://in-toto.io/Statement/v1","subject":[{"name":"demo",
            "digest":{"sha256":scope["artifact"]}}],"predicateType":d.PREDICATE,
            "predicate":dict(id="release",scope=scope,window=duration,suite="release",passed=True)})
    head=dict(tenant="demo",state="approved",policy=d.POLICY,window=duration,revision=1,previous=None,
              revoked=[],grants=grants,evidence={"release":ci})
    first=sign("authority",d.HEAD,head)
    write(out/"head-1.json",first)
    call("init")
    call("publish",out/"head-1.json")
    for req in requests.values():
        require(call("prepare",req)["decision"]=="allowed","unexpected initial decision")
    head.update(revision=2,previous=digest(encode(first)),revoked=["doc:"+digest(encode(grants["deployment"]))])
    write(out/"head-2.json",sign("authority",d.HEAD,head))
    changed=call("publish",out/"head-2.json")
    require(changed["reevaluated"]==["deployment-1"],"wrong invalidation set")
    denied=call("execute",requests["deployment"],artifact)
    accepted=call("execute",requests["payment"],artifact)
    require(denied["decision"]=="revoked" and denied["effects"]==[], "revoked rollout committed")
    require([p["effect"] for p in accepted["effects"]]==["charge","audit"],"missing managed payment effects")
    with closing(sqlite3.connect(db.resolve().as_uri()+"?mode=ro",uri=True)) as conn:
        counts={t:conn.execute("SELECT count(*) FROM "+t).fetchone()[0] for t in ("charges","audits","rollouts")}
    require(counts==dict(charges=1,audits=1,rollouts=0),"unexpected physical store contents")
    report=dict(service_clock="wall clock",release_ci=digest(encode(ci)),events=events,rows=counts)
    write(out/"report.json",report)
    print(json.dumps(dict(reevaluated=changed["reevaluated"],rows=counts)))
if __name__=="__main__":
    run(Path(sys.argv[1]))

