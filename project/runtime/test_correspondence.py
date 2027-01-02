"""Independent structured fixtures. Even adverse bodies get fresh local admission pins."""
import json
from pathlib import Path
import sys

from continuation import check, pin
from records import digest, encode, require
import profiles as host


def study_target(source):
    return dict(work="10.test/example",revision=1,source=digest(source),locator="table1",
                run="run-1",method="count-v1",events=1,total=4)


def practice_target():
    return dict(subject="entity-X",operation="operation-8",source=pin("source-7"),build=pin("build-42"),
                site="site-1",configuration="enabled",transaction="tx-8",tick=2,
                effect="entry-posted",observer="auditor-2")


def observations(research, scope, source=b"reviewed table"):
    if research:
        subject = "A"
        bodies = {
            "population":dict(run="run-1",cohort="A",total=4),
            "method":dict(run="run-1",method="count-v1",unit="percent"),
            "patient-result":dict(run="run-1",cohort="A",method="count-v1",events=1,total=4),
            "mapping":dict(citation=scope,work="10.test/example",revision=1,source=digest(source),
                           locator="table1"),
            "coverage":dict(run="run-1",cohort="A",total=4,observed=4),
            "review":dict(citation=scope,policy=1,approved=True)}
    else:
        subject = "entity-X"
        bodies = {
            "requirements":dict(operation="operation-8",limitations=["A","B"]),
            "source":dict(operation="operation-8",source=pin("source-7")),
            "build":dict(source=pin("source-7"),build=pin("build-42")),
            "deployment":dict(build=pin("build-42"),site="site-1",configuration="enabled"),
            "execution":dict(operation="operation-8",site="site-1",configuration="enabled",
                             build=pin("build-42"),transaction="tx-8",tick=2,effect="entry-posted"),
            "transaction":dict(operation="operation-8",transaction="tx-8",tick=2,commercial=True),
            "observation":dict(operation="operation-8",site="site-1",build=pin("build-42"),
                               transaction="tx-8",tick=2,effect="entry-posted",observer="auditor-2")}
    return {k:dict(role=k,subject=subject,**v) for k,v in bodies.items()}


def exhibits(bodies,scope):
    return [dict(kind=k,scope=scope,data=encode(v)) for k,v in bodies.items()]


def admitted(records):
    return {host.exhibit_pin(**r) for r in records}


def mutate(value):
    if type(value) is bool:
        return not value
    if type(value) is int:
        return value+1
    if type(value) is list:
        return value[:-1]
    return pin("unrelated") if len(value)==64 else value+"-other"


def fixture(research):
    source = b"reviewed table"
    row = dict(doi="doi:10.test/example",revision=1,bytes=digest(source),locator="table1",events=1,
               total=4,percent="25.00",unit="percent",cohort="A",subject="A",run="run-1",method="count-v1")
    target = practice_target()
    scope = pin(row) if research else host.prior_scope(target,["A"],["B"],(1,2),3)
    bodies = observations(research,scope)

    def packet(values):
        records = exhibits(values,scope)
        ws = host.witnesses(records,admitted(records))
        require(all(w["supported"] for w in ws),"test admission failed")
        if research:
            return dict(claim=dict(target=study_target(source),citation=scope,approvedCitation=scope,
                                   subject="A",cohort="A",premises=ws,mapped=True,qualifiers=True,
                                   policy=1,current=1,benchmark=True,training=False),
                        calculation=dict(events=1,total=4,numerator=1,denominator=4,units=True,
                                         cohort=True,mapped=True))
        return dict(target=target,limitations=["A","B"],references=[["A","B"]],earliest=1,latest=2,
                    cutoff=3,scope=scope,facts=ws,conflicted=False)

    def review(values):
        records = exhibits(values,scope)
        if research:
            return host.calculation(source,row,scope,premises=records,admissions=admitted(records),
                                    qualifiers=True,policy=1,current=1)
        return host.dossier(["A"],["B"],[["A","B"]],(1,2),3,records,[],target=target,
                            admissions=admitted(records))

    return scope, bodies, packet, review


def exercise(research):
    scope, bodies, packet, review = fixture(research)
    accepted = review(bodies)
    require(accepted["ready"] and accepted["corresponds"] and accepted["action"]=="hold","baseline")
    cases, summary, examples = [], {}, {}
    for role,body in bodies.items():
        edits = {key:dict(body,**{key:mutate(value)}) for key,value in body.items()}
        edits["absent"] = {k:v for k,v in body.items() if k!="subject"}
        edits["extra"] = dict(body,unreviewed=True)
        summary[role] = list(edits)
        for key,changed in edits.items():
            cases.append((role,key,packet({**bodies,role:changed})))
        # End-to-end host comparator for every role with an admitted wrong subject.
        rejected = review({**bodies,role:edits["subject"]})
        require(rejected["complete"] and not rejected["ready"] and rejected["mismatched"]==[role],
                "host accepted an unrelated exhibit")
        if role in ("patient-result","observation"):
            key = "cohort" if research else "transaction"
            mismatch = review({**bodies,role:edits[key]})
            require(mismatch["complete"] and not mismatch["ready"] and mismatch["mismatched"]==[role],
                    "wrong host diagnosis")
            examples[key] = mismatch
    inputs = [x[2] for x in cases]
    outputs = check("research" if research else "dossier",inputs)
    for (role,key,_),v in zip(cases,outputs,strict=True):
        require(v["complete"] and not v["ready"] and not v["corresponds"] and v["mismatched"]==[role],
                "wrong verdict "+role+"/"+key)
    if research:
        require(not any(check("assertion",[s["claim"] for s in inputs])),"assertion bypass")
        # Same fraction and a complete record set, but the count belongs to a different population.
        sample = packet(bodies)
        sample["calculation"].update(events=2,total=8)
        v, = check("research",[sample])
        require(v["arithmetic"]=="established" and not v["countsMatch"] and not v["ready"] and not v["corresponds"],
                "proportional count substitution")
    else:
        sample = packet(bodies)
        sample["latest"] = 1
        v, = check("dossier",[sample])
        require(v["timing"]=="within" and not v["targetValid"] and not v["ready"] and not v["corresponds"],
                "tick outside period")
    return dict(admittedMismatchesRejected=len(cases),mutations=summary,wrongSubjects=len(bodies),examples=examples,
                completeControl=accepted,disputedTarget=v)


if __name__=="__main__":
    results = {name:exercise(name=="research") for name in ("research","prior-use")}
    Path(sys.argv[1]).write_bytes((json.dumps(results,indent=2)+"\n").encode())
    for name,r in results.items():
        print(name,r["admittedMismatchesRejected"],"admitted mismatches rejected")
