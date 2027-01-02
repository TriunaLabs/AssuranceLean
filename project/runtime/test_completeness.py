"""Compare the compiled Lean entry points against a separate category-by-category oracle."""
from itertools import product
import json
from pathlib import Path
import sys

from continuation import check, pin
from records import digest, require
import profiles as host
from test_correspondence import observations, exhibits, study_target, practice_target

# Deliberately independent of both the Lean lists and the host fixture vocabulary.
RESEARCH = ("population", "method", "patient-result", "mapping", "coverage", "review")
PRIOR = ("requirements", "source", "build", "deployment", "execution", "transaction", "observation")


def exercise(research):
    names = RESEARCH if research else PRIOR
    mode = "research" if research else "dossier"
    scope = pin([mode, "claim-1"])
    bodies = observations(research,scope)
    valid = [dict(kind=k,scope=scope,digest=pin(bodies[k]),supported=True,body=bodies[k]) for k in names]

    def submission(records):
        if not research:
            return dict(target=practice_target(),scope=scope, limitations=["A","B"], references=[["A"]], earliest=1, latest=2,
                        cutoff=3, facts=records, conflicted=False)
        return dict(claim=dict(target=study_target(b"reviewed table"),citation=scope, approvedCitation=scope, subject="A", cohort="A",
                               premises=records, mapped=True, qualifiers=True, policy=1, current=1,
                               benchmark=True, training=False),
                    calculation=dict(events=1, total=4, numerator=1, denominator=4, units=True,
                                     cohort=True, mapped=True))

    def evaluate(cases):
        for start in range(0,len(cases),128):
            batch = cases[start:start+128]
            inputs = [submission(records) for _,records,_ in batch]
            verdicts = check(mode,inputs)
            if research:
                assertions = check("assertion",[row["claim"] for row in inputs])
                require(assertions == [v["ready"] for v in verdicts], "research gates diverged")
            for (label,_,expected),v in zip(batch,verdicts,strict=True):
                ok = expected == []
                require(v["ready"] is ok and v["complete"] is ok, f"{mode}: wrong verdict {label}")
                require(v["corresponds"] is ok, f"{mode}: wrong correspondence {label}")
                if expected is not None:
                    require(v["missing"] == expected, f"{mode}: wrong deficit {label}")

    # 0 absent, 1 supplied without support, 2 supplied and supported.
    matrix = []
    for states in product(range(3), repeat=len(names)):
        records = [dict(w,supported=(state==2)) for w,state in zip(valid,states) if state]
        expected = [k for k,state in zip(names,states) if state!=2]
        matrix.append((states,records,expected))
    evaluate(matrix)
    adverse = [("legacy singleton",[True],None), ("anonymous full",[True]*len(names),None),
               ("extra",valid+[dict(valid[0],kind="unrelated",digest=pin("extra"))],None),
               ("extra duplicate",valid+[valid[0]],None), ("missing digest",[{}],None)]
    for i,k in enumerate(names):
        other = valid[(i+1)%len(names)]
        for label,edit in [
                ("duplicate category",dict(kind=other["kind"])),
                ("reused exhibit",dict(digest=other["digest"])),
                ("substitution",dict(kind="unrelated")),("stale scope",dict(scope=pin("old"))),
                ("cross-profile",dict(kind="execution" if research else "patient-result")),
                ("empty digest",dict(digest="")),("bad digest",dict(digest="z"*64)),
                ("untyped support",dict(supported="true"))]:
            altered = valid.copy()
            altered[i] = dict(valid[i],**edit)
            adverse.append((k+" "+label,altered,None))
    evaluate([("reordered",valid[::-1],[]),*adverse,("intact",valid,[])])

    sample = submission(valid)
    negative = []
    if research:
        for edit in [dict(current=2),dict(policy=None,current=None),dict(current=None),
                     dict(qualifiers=False),dict(training=True),dict(subject="B"),
                     dict(approvedCitation=pin("revised")),dict(mapped=False)]:
            negative.append(dict(sample,claim=dict(sample["claim"],**edit)))
        for edit in [dict(total=0),dict(numerator=2),dict(mapped=False),dict(units=False)]:
            negative.append(dict(sample,calculation=dict(sample["calculation"],**edit)))
    else:
        negative.extend(dict(sample,**edit) for edit in [dict(conflicted=True),dict(earliest=5),
                                                        dict(cutoff=1),dict(limitations=[])])
    require(all(v["complete"] and not v["ready"] for v in check(mode,negative)),
            "complete evidence alone must not authorize use")
    return dict(required=names,ternaryCases=len(matrix),eligible=1,rejected=len(matrix)-1,
                malformedOrSubstituted=len(adverse),otherGates=len(negative),reordered=True)


def replay_host(research):
    source = b"reviewed table"
    row = dict(doi="doi:10.test/example",revision=1,bytes=digest(source),locator="table1",run="run-1",method="count-v1",
               events=1,total=4,percent="25.00",unit="percent",cohort="A",subject="A")
    target = practice_target()
    names = RESEARCH if research else PRIOR
    scope = pin(row) if research else host.prior_scope(target,["A"],["B"],(1,2),3)
    records = exhibits(observations(research,scope,source),scope)
    admitted = {host.exhibit_pin(**w) for w in records}

    def review(items, approvals=admitted, revised=False):
        if research:
            work = dict(row,revision=2) if revised else row
            return host.calculation(source,work,pin(work),premises=items,admissions=approvals,
                                    qualifiers=True,policy=1,current=1)
        return host.dossier(["A"],["B"],[["A"]],(1,2),3,items,[],
                            target=dict(target,subject="other") if revised else target,admissions=approvals)

    accepted = review(records)
    require(accepted["ready"] and accepted["action"]=="hold","complete controls")
    deficits = {}
    for i,k in enumerate(names):
        rest = records[:i]+records[i+1:]
        result = review(rest)
        require(result["missing"]==[k] and not result["ready"],"missing "+k)
        deficits[k] = result["missing"]
    for test in [review(records, set()),review(records,revised=True),review(records+records[:1]),
                 review([dict(records[0],data=b"{}"),*records[1:]]),
                 review([dict(records[0],kind=names[1]),dict(records[1],kind=names[0]),*records[2:]])]:
        require(not test["ready"] and test["action"]=="hold","stale or relabeled exhibit")
    if research:
        rejected = review([])
        require(rejected["arithmetic"]=="established" and not rejected["ready"],"arithmetic shortcut")
        require(not host.calculation(source,row,pin(row),premises=records,admissions=admitted,
                                    qualifiers=True)["ready"], "missing policy")
    else:
        rejected = review([records[4]])
        require(not rejected["ready"] and len(rejected["missing"])==6, "execution shortcut")
    return dict(omissions=deficits,shortcut=rejected,complete=accepted)


if __name__ == "__main__":
    results = {}
    for key,research in (("research",True),("prior-use",False)):
        direct = exercise(research)
        results[key] = dict(compiled=direct,host=replay_host(research))
        print(key, direct["ternaryCases"], "evidence combinations passed")
    Path(sys.argv[1]).write_bytes((json.dumps(results,indent=2)+"\n").encode())
