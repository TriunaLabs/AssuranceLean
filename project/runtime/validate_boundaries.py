"""Exercise failures after staging and before an application batch becomes visible."""
import json
from pathlib import Path
import sqlite3
import sys
from contextlib import closing
from validate_adapters import Scenario, records, read, write, require, encode, sign, digest, docs

def check(root):
    s = Scenario(root,False)
    results = {}
    # Inject an I/O-like failure after inserting both application rows. SQLite must
    # also roll back the first authorization receipt and the attempt finalization.
    with closing(sqlite3.connect(s.db)) as db:
        db.execute("CREATE TRIGGER fail_audit BEFORE INSERT ON audits "
                   "BEGIN SELECT RAISE(ABORT,'forced audit sink failure'); END")
        db.commit()
    try:
        s.run("sql","accept")
    except sqlite3.IntegrityError as e:
        require(str(e)=="forced audit sink failure",str(e))
        results["auditWriteFailure"] = str(e)
    else:
        raise AssertionError("failed audit sink committed")
    for table in ("charges","audits","jobs","application_events"):
        require(records(s.db,"SELECT count(*) AS n FROM "+table)==[{"n":0}],"partial commit in "+table)

    req = read(s.requests["rust-accept"])
    require(s.rt.prepare(req)["decision"]=="allowed","invalid preparation")
    head = docs.head(s.head,s.roots)
    import base64
    payload=json.loads(base64.b64decode(s.head["payload"]))
    payload.update(revision=2,previous=head["hash"],revoked=["doc:"+digest(encode(req))])
    fresh=sign(s.keys["authority"],docs.HEAD,payload)
    write(root/"revocation.json",fresh)
    require(s.rt.publish(fresh)==["rust-accept"],"incorrect affected attempts")
    revoked=s.run("rust","accept")
    require(revoked["decision"]=="revoked" and not s.rows("rust"),"revoked site published")
    results["revokedAfterPrepare"]=revoked
    wrong=root/"different.json"
    wrong.write_bytes(b"{}")
    try:
        s.call("execute",s.requests["infrastructure-accept"],wrong)
    except ValueError as e:
        require(str(e)=="artifact bytes mismatch",str(e))
        results["changedManifest"]=str(e)
    else:
        raise AssertionError("substituted artifact committed")
    require(not s.rows("infrastructure"),"wrong route published")
    remote=Scenario(root/"foreign-environment",False,environment="remote")
    require(remote.rt.prepare(read(remote.requests["rust-accept"]))["decision"]=="allowed",
            "remote target lacked modeled authority")
    try:
        remote.run("rust","accept")
    except ValueError as e:
        require(str(e)=="unsupported execution environment",str(e))
        results["foreignEnvironment"]=str(e)
    else:
        raise AssertionError("foreign target published locally")
    require(not remote.rows("rust"),"cross-environment route published")
    write(root/"controls.json",results)
    print("PASS late-write rollback, revocation after prepare, artifact substitution, foreign environment")

if __name__=="__main__":
    check(Path(sys.argv[1]).resolve())
