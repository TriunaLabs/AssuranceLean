"""Drive the same agent API with and without a contribution store. Record all trials."""
import argparse
from contextlib import ExitStack
from pathlib import Path
import json
import sys
from time import perf_counter
from workflow import Workflow, WorkflowError, ROOT, NS, MODULE, mandatory


WORKLOAD = ("TenantFlags","RetryFlag","TenantQuotas","RetryCount","TenantMessages","RetryMessage",
            "TenantCounters","RetryPair","ScopedPermit")


def write(path,value):
    path.write_text(json.dumps(value,indent=2,ensure_ascii=True)+"\n",encoding="utf8")


def checked(condition,message):
    if not condition:
        raise AssertionError(message)


def timed(call):
    start=perf_counter()
    result=call()
    return result,round(perf_counter()-start,3)


def request(service,name):
    goal=service.goal("AgentGoals."+name)
    return dict(goal=goal["name"],pin=goal["pin"])


def delta(after,before):
    return {k:after[k]-before[k] for k in before}


def benchmark(service,output):
    data={"requests":[request(service,g) for g in WORKLOAD]}
    before=service.metrics.copy()
    result,seconds=timed(lambda:service.execute("batch",data))
    checked(result["verdict"]=="checked",str(result)[-3500:])
    write(output,result)
    scores=[dict(goal=r["goal"],pin=r["pin"],trials=len(r["trials"]),
                 failed=sum(not t["closed"] for t in r["trials"]),rules=r["usedRules"])
            for r in result["answers"]]
    return dict(seconds=seconds,measured=delta(service.metrics,before),scores=scores)


def run(out):
    out.mkdir(parents=True,exist_ok=False)
    with ExitStack() as stack:
        def actor(file):
            service=Workflow(out/file)
            stack.callback(service.close)
            return service
        base=actor("baseline.sqlite")
        checked(len(base.catalog)==16,"baseline catalog changed; review benchmark")
        write(out/"goals.json",base.execute("goals",{}))
        found=base.execute("discover",dict(query="tenant keyed writes",domain="isolation"))
        checked(any(r["name"]=="AssuranceLib.other_tenant_unchanged" and r["operationalPremises"]
                    and r["directDependencies"] for r in found),"discovery missed reviewed rule")
        write(out/"discovery.json",found)
        print("Base catalog and independent goals checked",flush=True)
        cold=benchmark(base,out/"baseline.json")
        print("Baseline batch checked",flush=True)

        publisher=actor("shared.sqlite")
        before=publisher.metrics.copy()
        start=perf_counter()
        publications=[]
        for general,name,dependency in (("TwoWrites","two_writes_isolate","AssuranceLib.other_tenant_unchanged"),
                                       ("StableObservation","stable_observation","AssuranceLib.replay_stable")):
            q=request(publisher,general)
            solved=publisher.execute("solve",q)
            checked(solved["verdict"]=="checked",str(solved)[-3500:])
            checked(dependency in solved["usedRules"],"general proof did not reuse expected library rule")
            submission=dict(**q,name=name,recipe=solved["recipe"])
            published=publisher.execute("contribute",submission)
            checked(published["verdict"]=="published" and dependency in published["receipt"]["dependencies"],
                    "published term lost source dependency")
            publications.append(dict(construction=solved,submission=submission,published=published))
            print("Published",name,flush=True)
        setup=dict(seconds=round(perf_counter()-start,3),measured=delta(publisher.metrics,before))
        write(out/"publications.json",publications)
        export=publisher.execute("export",{})
        (out/(MODULE+".lean")).write_text(export["source"],encoding="utf8")

        start=perf_counter()
        consumer=actor("shared.sqlite")
        opening=dict(seconds=round(perf_counter()-start,3),measured=consumer.metrics.copy())
        checked(len(consumer.catalog)==18,"new agent did not see contributions")
        registered=consumer.execute("discover",dict(query="stable observation",domain="recovery"))
        checked(any(r["name"]==NS+"stable_observation" and r["obligation"]=="AgentGoals.StableObservation"
                    and r["statement"] for r in registered),"contribution not discoverable")
        write(out/"downstream-discovery.json",registered)
        hot=benchmark(consumer,out/"reuse.json")
        for i,g in enumerate(WORKLOAD):
            checked(cold["scores"][i]["pin"]==hot["scores"][i]["pin"],"workload changed")
            expected=("AssuranceLib.scoped_authority" if g=="ScopedPermit" else
                      NS+("two_writes_isolate" if g.startswith("Tenant") else "stable_observation"))
            checked(expected in hot["scores"][i]["rules"],"downstream proof did not use "+expected)
        c,h=cold["measured"]["proofBodyTrials"],hot["measured"]["proofBodyTrials"]
        extra=setup["measured"]["proofBodyTrials"]+opening["measured"]["proofBodyTrials"]
        write(out/"benchmark.json",dict(workload=WORKLOAD,baseline=cold,reuse=hot,publicationSetup=setup,
              consumerOpen=opening,avoidedDownstreamTrials=c-h,downstreamReductionPercent=round(100*(c-h)/c,2),
              extraSetupAndReloadTrials=extra,netTrialsAvoided=c-h-extra,
              netReductionPercent=round(100*(c-h-extra)/c,2)))
        print("Reuse batch checked",c,"->",h,"candidate trials;",extra,"setup/reload trials",flush=True)

        controls={}
        target=request(consumer,"ScopedPermit")
        broken=dict(**target,recipe=[dict(op="apply",rules=["AssuranceLib.disjoint_commute"])])
        repaired=consumer.execute("repair",broken)
        checked(repaired["verdict"]=="checked" and not repaired["trials"][0]["closed"] and
                repaired["trials"][0]["stage"]=="lean" and repaired["pin"]==target["pin"]
                and "AssuranceLib.scoped_authority" in repaired["usedRules"],"failed repair")
        controls["repair"]=repaired
        missing=consumer.execute("repair",dict(**request(consumer,"MissingLease"),recipe=repaired["recipe"]))
        checked(missing["verdict"]=="rejected" and not any(t["closed"] for t in missing["trials"]),
                "missing lease accepted")
        controls["missingLease"]=missing
        overlap=consumer.execute("solve",request(consumer,"OverlappingWrite"))
        checked(overlap["verdict"]=="rejected","overlapping write accepted")
        controls["overlappingWrite"]=overlap
        def rejected(label,action,data,fragment):
            try:
                consumer.execute(action,data)
            except WorkflowError as e:
                checked(fragment in str(e),str(e))
                controls[label]={"verdict":"rejected","diagnostic":str(e)}
            else:
                raise AssertionError(label+" succeeded")
        rejected("stalePin","solve",dict(target,pin="old"),"pin mismatch")
        rejected("arbitraryProofText","check",dict(target,recipe=[dict(op="sorry")]),"unknown proof operation")
        rejected("unknownRule","check",dict(target,recipe=[dict(op="apply",rules=["Agent.unknown"])]),"unknown registered rule")
        revision=consumer.rev
        rejected("falseContribution","contribute",dict(**request(consumer,"MissingLease"),name="bad",
                 recipe=repaired["recipe"]),"catalog could not be checked")
        retry=consumer.execute("contribute",publications[0]["submission"])
        checked(retry["verdict"]=="already-published" and retry["revision"]==revision,"unstable retry")
        controls["duplicatePublication"]=retry
        rejected("nameConflict","contribute",dict(publications[1]["submission"],name="two_writes_isolate"),"name conflict")
        consumer.snapshot()
        checked(consumer.rev==revision and NS+"bad" not in consumer.catalog,"failed contribution mutated catalog")
        controls["registryAfterRejection"]=dict(revision=consumer.rev,rules=len(consumer.catalog))
        for label,source,error in [
           ("weakened","theorem easier : True := trivial\n#agent_receipt easier against AgentGoals.TwoWrites","declaration target changed"),
           ("newAxiom","axiom oracle : AgentGoals.TwoWrites\ntheorem derived : AgentGoals.TwoWrites := oracle\n#agent_receipt derived against AgentGoals.TwoWrites","forbidden axiom oracle")]:
            code,log,_=consumer.compile("BadControl","import AssuranceAgent.Check\nimport AssuranceAgent.Goals\n"+source)
            checked(code!=0 and error in log,log)
            controls[label]=dict(verdict="rejected",diagnostic=log)
        code,log,_=consumer.compile("Counterexamples",(ROOT/"Tests/AgentCounterexamples.lean").read_text(encoding="utf8"))
        checked(code==0,log)
        controls["counterexamples"]=dict(verdict="checked",kernelReplay=True)
        # Compile/export under a distinct module name and consume it without opening a proof store.
        code,log,_=base.compile("PublishedAgentRules",export["source"])
        checked(code==0,log)
        sample="import PublishedAgentRules\ntheorem downstream : AgentGoals.RetryCount := by\n  unfold AgentGoals.RetryCount\n  intros\n  apply AssuranceLib.Agent.stable_observation <;> assumption\n#agent_receipt downstream against AgentGoals.RetryCount\n"
        code,log,events=base.compile("FreshConsumer",sample)
        checked(code==0 and NS+"stable_observation" in events[-1]["dependencies"],log)
        controls["standardLeanImport"]=events[-1]
        write(out/"controls.json",controls)
        # Drive the user-facing CLI in a new process, including JSON request-file handling.
        write(out/"request.json",request(consumer,"TenantFlags"))
        result=json.loads(mandatory([sys.executable,"-B",str(ROOT/"agent/workflow.py"),"--store",str(out/"shared.sqlite"),
                          "solve","--request",str(out/"request.json")],ROOT))
        checked(result["verdict"]=="checked" and NS+"two_writes_isolate" in result["usedRules"],"CLI reuse failed")
        write(out/"cli-receipt.json",result)
        write(out/"result.json",dict(verdict="PASS",lean=consumer.version,context=consumer.context,
              baseRules=16,publishedRules=2,controls=list(controls),workload=len(WORKLOAD)))
        print("PASS positive, negative, repair, publication, independent import and CLI controls",flush=True)

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("output",type=Path)
    run(p.parse_args().output.resolve())
