"""Internal two-profile replay. Fixture signers and live host readers never leave the test."""
import json
from itertools import product
from pathlib import Path
import sqlite3
import sys
import unittest
from time import perf_counter_ns
from math import ceil
from securesystemslib.signer import CryptoSigner

import continuation as c
from continuation import one, check, pin
import custody as m
import profiles as p
from test_correspondence import observations, exhibits, study_target, practice_target
from disclosure import Broker
from guarded_review import Policy, Context
from inquiry import Inquiry, catalog, challenges
from records import digest, encode
import test_selective as fixtures
from test_guarded import Staging, PROFILES


def tag(recipient):
    return dict(sensitivity=1,native=False,trusted=True,purposes=["review"],audience=[recipient],expiry=18)


def latency(fn):
    samples = []
    for _ in range(20):
        start = perf_counter_ns()
        fn()
        samples.append(perf_counter_ns()-start)
    return percentiles(samples)


def percentiles(samples):
    return {f"p{x}":sorted(samples)[ceil(x*len(samples)/100)-1] for x in (50,95,99)}


class Run(unittest.TestCase):
    sign, proposal, approve, rows = Staging.sign, Staging.proposal, Staging.approve, Staging.rows

    def bootstrap(self, profile, invoice, database=None):
        use_invoice = invoice is not None
        if not use_invoice:
            invoice = {"packet":pin("local-review")}
        f = self.f = fixtures.Selective.setup_case(self,profile,database)
        self.keys = {r:CryptoSigner.generate_ed25519() for r in ("authority","issuer","ci","service")}
        roots = {"keys":{r:dict(id=k.public_key.keyid,key=k.public_key.to_dict()) for r,k in self.keys.items()}}
        policy = Policy("session1","worker","operator",5,65536,10,(("a","b"),("c","d"),("e","f")),True,True,True)
        scope = f.ledger.scope
        tree = {"SKILL.md":"Local status", "lock":{"module":"1"},
                "manifest":dict(name="status",version="1",source="internal",tools=["status"],
                                read=["review-state"],write=[],sinks=["reviewer"],profile="local-shadow")}
        lpc = c.intent(dict(lpc_version="0.5",status="active",contract_id=profile,revision=1,
                            objective=dict(statement=f.target)))
        env = dict(lpc=lpc,receiver="reviewer",sender="author",tools=["status"],profile=profile,
                   provider="local",model="fixture",schema=1,consent=True,covered=True,skill=c.package(tree),
                   vaultKey="ephemeral",route="shadow",policy=invoice["packet"],proof=f.policy.proofs.receipt,epoch=1)
        core = dict.fromkeys(c.CORE,"synthetic")
        core.update(objective=f.target,finding=invoice["packet"])
        owner = dict(schema="intent/1",scope=scope,lpc=lpc,skill=env["skill"],receiver="reviewer",
                     required=list(c.CORE),content={k:pin(v) for k,v in core.items()},expiry=18)
        host = c.Environment(lambda:env,pin(owner))
        invoice_row = ["yes"]*7
        def session(actor):
            args = f.ledger,policy,roots,Context(scope,actor),host
            if use_invoice:
                return p.InvoiceSession(*args,read_invoice=lambda:(invoice_row,1,pin("fixture")))
            return c.Session(*args)
        a,w = session("operator"),session("worker")
        self.admin,self.worker = a,w
        a.install()
        def node(k,v):
            return dict(scope=scope,key=k,revision=1,kind="text",parents=[],body=pin(v),label=tag("reviewer"))
        records = [node(k,v) for k,v in core.items()]
        raw = dict(node("private","never-forward"),kind="native",label=dict(tag("reviewer"),native=True))
        records.append(raw)
        for k in c.TRANSFORMS:
            records.append(dict(node(k,"hidden"),kind=k,parents=[dict(key=records[-1]["key"],pin=pin(records[-1]))]))
        self.assertEqual(sum(c.portable(records,scope,"reviewer",10).values()),len(core))
        self.assertRaises(ValueError,c.derive,records[::-1],scope)
        self.assertRaises(ValueError,c.derive,records,"other")
        def signed(obj,role,media):
            return encode(self.sign(obj,role,media))
        def bundle(content=core, ready=True):
            log = a._load()
            basis = a._basis(log)[2]
            offer = signed(dict(schema="offer/1",basis=basis,lineage=pin(records),core=pin(content),
                                previous=log[-1]["head"] if log else a.config,expiry=17),"issuer",c.OFFER)
            ack = signed(dict(schema="ack/1",offer=digest(offer),receiver="reviewer",basis=basis,ready=ready),
                         "service",c.ACK)
            review = signed(dict(schema="skill/1",skill=env["skill"],expiry=18,controls="enforced"),"ci",c.SKILL)
            return signed(owner,"authority",c.OWNER),offer,ack,review,tree,records,content
        return env, tree, invoice_row, bundle, core, records, signed

    def session(self, profile, invoice):
        env, tree, invoice_row, bundle, core, records, signed = self.bootstrap(profile,invoice)
        a,w,f = self.admin,self.worker,self.f
        self.assertRaises(ValueError,a.accept,*bundle(ready=False))
        self.assertRaises(ValueError,a.accept,*bundle(dict(core,unknown="edited")))
        self.assertRaises(ValueError,a.accept,*bundle({k:v for k,v in core.items() if k!="correction"}))
        invoice_row[5] = "unknown"
        self.assertRaises(ValueError,a.accept,*bundle())
        invoice_row[5] = "yes"
        initial = bundle()
        report = a.accept(*initial)
        self.assertEqual(report["retained"],list(c.CORE))
        self.assertNotIn(b"never-forward",encode(report))
        self.assertTrue(w.status(tree,"status")["ready"])
        self.assertRaises(ValueError,w.status,tree,"write")
        self.assertRaises(ValueError,w.status,dict(tree,lock={}),"status")
        for field in ("provider","model","policy","proof","route","epoch","vaultKey","lpc","skill","receiver"):
            old = env[field]
            env[field] = "changed"
            self.assertFalse(w.snapshot()["fresh"])
            env[field] = old
        scope = f.ledger.scope
        vault = c.Vault(scope,"ephemeral",b"private state")
        permit = dict(schema="native/1",basis=a._basis(a._load())[2],scope=scope,parent=vault.source,
                      edge="append-review",nonce="once",expiry=12)
        def append(**change):
            return vault.append(a,signed(dict(permit,**change),"authority",c.NATIVE))
        self.assertRaises(ValueError,append,expiry=10)
        self.assertRaises(ValueError,append,edge="copy")
        self.assertEqual(append(),"acknowledged")
        self.assertRaises(ValueError,append,nonce="twice")
        vault.erase()
        self.assertRaises(ValueError,append)
        job = self.proposal("prior","nonce1")
        self.assertEqual(w.reserve(*job)["phase"],"reserved")
        a.withdraw()
        self.assertRaises(ValueError,a.accept,*initial)
        a.accept(*bundle())
        self.assertFalse(w.consume(*job[1:])["deliver"])
        job = self.proposal("invoice","nonce2")
        self.assertTrue(invoice["eligible"])
        self.assertEqual(w.reserve(*job)["phase"],"reserved")
        self.assertTrue(w.consume(*job[1:])["deliver"])
        self.assertRaises(ValueError,w.consume,*job[1:])
        self.assertEqual(self.rows(),1)
        job = self.proposal("revised","nonce3")
        self.assertEqual(w.reserve(*job)["phase"],"reserved")
        env["policy"] = pin("tightened")
        invoice_row[4] = "no"
        self.assertFalse(w.consume(*job[1:])["deliver"])
        self.assertEqual(self.rows(),1)
        invoice_row[4] = "yes"
        env["epoch"] += 1
        a.withdraw()
        env["policy"] = invoice["packet"]
        a.accept(*bundle())
        original = w.snapshot()
        self.assertFalse(c.portable(records,scope,"reviewer",18)["objective"])
        metrics = dict(snapshot=latency(w.snapshot), full=latency(lambda:f.ledger.snapshot(f.clock)))
        objection = fixtures.Selective.signal(self,f,"objection","adverse",9,14)
        f.ledger.append(objection)
        self.assertFalse(w.snapshot()["fresh"])
        self.assertRaises(ValueError,w.status,tree,"status")
        watch = f.ledger.monitor
        self.assertEqual(watch.step(),"PUBLISHED")
        changed = watch.latest()
        self.assertFalse(changed["ready"][f.target])
        self.assertTrue(w.snapshot(as_known=original["sequence"],effective_at=10)["ready"])
        head = a.control("pause")
        a.control("pause",acknowledge=head)
        self.assertFalse(w.snapshot()["fresh"])
        events,cursor = w.events(limit=2)
        while cursor.sequence<len(a._load()):
            page,cursor = w.events(cursor,limit=2)
            events.extend(page)
        self.assertEqual(events,w.events()[0])
        self.assertNotIn(b"never-forward",encode(events))
        return dict(profile=profile,projection=report,events=events,watermark=cursor.sequence,
                    stream=pin([profile,cursor.sequence,events]),source=f.target,
                    asKnown=original["ready"],current=changed["ready"][f.target],
                    affected=changed["reopened"],proof=env["proof"],latencyNs=metrics)


    def measure(self):
        # Additional signed objections at a fixed tick after the exported replay.
        f = self.f
        watch = f.ledger.monitor
        fences, publications, full = [], [], []
        for n in range(20):
            event = fixtures.Selective.signal(self,f,"objection",f"extra-{n}",9,14)
            t = perf_counter_ns()
            f.ledger.append(event)
            self.assertTrue(watch.latest()["fenced"])
            fences.append(perf_counter_ns()-t)
            t = perf_counter_ns()
            self.assertEqual(watch.step(),"PUBLISHED")
            publications.append(perf_counter_ns()-t)
            latest = watch.latest()
            self.assertEqual(latest["pending"],0)
            t = perf_counter_ns()
            all_rows = f.ledger.snapshot(f.clock)
            full.append(perf_counter_ns()-t)
            self.assertEqual(latest["ready"],{k:v["ready"] for k,v in all_rows.items()})
        return dict(fence=percentiles(fences),selective=percentiles(publications),pairedFull=percentiles(full))

    def egress(self):
        scope = self.f.ledger.scope
        grants = set()
        p = dict(scope=scope,recipient="local-review",purpose="review",redirect=False,covered=True,
                 observed=True,epoch=1,policy="fixed",ontology="one",script="one",limit=2,
                 window=1,now=10,label=tag("local-review"),allowed=True)
        def grant(category, token):
            value = {"site":"east","time":"evening","class":"review"}[category]
            permit = dict(token=pin(token),category=category,payload=pin({category:value}),
                          basis=pin({k:v for k,v in p.items() if k!="now"}))
            grants.add((scope,pin(permit)))
            return permit
        def broker(db):
            return Broker(db,scope,lambda:p,lambda s,k:(s,k) in grants)
        b = broker(self.f.db)
        log = []
        def read(key):
            log.append(key)
            return encode({key:{"site":"east","time":"evening","class":"review"}[key]})
        first = grant("site",1)
        self.assertRaises(ValueError,b.reserve,dict(first,token=pin(2)),read)
        self.assertFalse(log)
        body = b.reserve(first,read)
        second = sqlite3.connect(self.db_path)
        try:
            peer = broker(second)
            self.assertRaises(ValueError,peer.reserve,grant("time",2),read)
            self.assertEqual(log,["site"])
            self.assertEqual(peer.reconcile(first["token"]),"unknown")
            self.assertRaises(ValueError,peer.send,first,body+b" ")
            peer.send(first,body)
            self.assertRaises(ValueError,b.send,first,body)
            self.assertEqual(b.reconcile(first["token"]),"observed")
            other = grant("class",3)
            payload = b.reserve(other,read)
            self.assertRaises(ValueError,peer.reserve,grant("class",4),read)
            for key in ("script","epoch","policy","ontology","recipient","redirect","covered","observed","now"):
                old = p[key]
                p[key] = 18 if key=="now" else not old
                self.assertRaises(ValueError,b.send,other,payload)
                p[key] = old
            self.assertEqual(list(b.index().values()),[{"site","class"}])
        finally:
            second.close()

    def assets(self):
        owners = {"store":["a"],"decrypt":["b"],"backup":["b"]}
        routes = [("sealed",True,["store","decrypt"]),("infer",False,["store"])]
        model, ok = m.custody(owners,routes,True)
        self.assertEqual(ok["status"],"separated")
        self.assertEqual(m.custody(dict(owners,backup=["a","b"]),routes,True)[1]["witnesses"],["sealed"])
        self.assertEqual(m.custody(owners,routes,False)[1]["status"],"unknown")
        scope = self.f.ledger.scope
        data = b"synthetic"
        asset = dict(scope=scope,revision=1,content=digest(data),location="local",owner="test",
                     purpose="review",parent=None,replicas=["local"])
        grant = dict(scope=scope,asset=pin(asset),destination="local-sealed",model=pin(model),
                     action="sealed-copy",expiry=12,budget=9,copies=1,nonce=pin(1))
        def send(t=10, source=asset, **edits):
            g = dict(grant,**edits)
            return m.transfer(self.f.db,scope,source,data,model,g,lambda s,k:s==scope and k==pin(g),t)
        for edit in [dict(action="infer"),dict(budget=8),dict(t=12),dict(destination="external"),
                     dict(source=dict(asset,replicas=["new"]))]:
            self.assertRaises(ValueError,send,**edit)
        self.assertEqual(send(),"receipt-only")
        self.assertRaises(ValueError,send,nonce=pin(2))

    def leases(self):
        person, g, h = [("tenant",k) for k in ("user","role","group")]
        edges = {person:[g],g:[h],h:[g]}
        self.assertRaises(ValueError,m.reachable,person,{person:[("other","role")]})
        a = dict(principal=g,interval=(2,6),active=True,condition=True,deny=False,revoked=False)
        b = dict(a,principal=h,interval=(4,8))
        policy = dict(coverage=True,nativeRight=True,ticket=True,independent=True,conflict=False,
                      duration=6,renewals=2)
        def evaluate(rows,t=5,**changes):
            return m.access(person,edges,rows,(2,9),t,**dict(policy,**changes))
        self.assertEqual(evaluate([a,b])["duration"],6)
        self.assertTrue(evaluate([a,b])["allowed"])
        self.assertEqual(evaluate([dict(a,revoked=True),b])["paths"],[[person,g,h]])
        self.assertFalse(evaluate([a,dict(b,deny=True)])["allowed"])
        self.assertFalse(evaluate([dict(a,active=False)])["allowed"])
        self.assertFalse(evaluate([a,b],8)["allowed"])
        for edit in [dict(duration=5),dict(renewals=1),dict(independent=False),dict(nativeRight=False),
                     dict(coverage=False),dict(conflict=True),dict(ticket=False)]:
            self.assertFalse(evaluate([a,b],**edit)["allowed"])
        self.assertEqual(m.conflicts([1],[4],True),[1,4])
        self.assertIsNone(m.conflicts([1],[4],False))
        for system in ("Entra","Azure","AzureDevOps","Ivanti"):
            page = dict(system=system,tenant="tenant",version="fixture/1",at=2,until=8,cursor="first",
                        next="after",complete=True,items=[dict(id="user")])
            pages = [page,dict(page,cursor="after",next=None,items=[])]
            self.assertIn("user",m.connector(pages,"tenant",system,5))
            self.assertRaises(ValueError,m.connector,pages[:1],"tenant",system,5)
            self.assertRaises(ValueError,m.connector,pages,"tenant",system,8)

    def inquiry(self,profile):
        models = [[False,False,False],[False,True,True],[True,False,True],[True,True,False]]
        cert = catalog(models,[0,1,2],models[0])
        self.assertEqual(len(cert["exam"]),3)
        self.assertFalse(catalog(models,[0],models[0])["exam"])
        self.assertFalse(catalog(models,[0,1,2],[True]*3)["survivors"])
        trials = []
        for advice in (None,1,2):
            learner = Inquiry(profile,models,[1,1,3],2)
            plan = learner.freeze(advice)
            self.assertRaises(ValueError,learner.observe,dict(plan,cost=0),"first",True)
            learner.observe(plan,"first",False)
            self.assertEqual(learner.state()[1],"unresolved")
            self.assertRaises(ValueError,learner.observe,plan,"second",False)
            later = learner.freeze()
            learner.observe(later,"second",False)
            self.assertEqual(learner.state(),([tuple(models[0])],"unique-in-catalog",2))
            learner.withdraw("first")
            self.assertEqual(learner.state()[1],"unresolved")
            self.assertEqual(learner.freeze()["remaining"],0)
            trials.append(dict(plan=plan,second=later,reopened=True))
        return dict(certificate=cert, trials=trials, witnesses=challenges())

    def packets(self,profile):
        def retry(db,amount,ok=True):
            auth = pin([profile,"purchase","vendor",amount]) if ok else None
            return p.payment(db,profile,"purchase","vendor",amount,auth)
        self.assertEqual(retry(self.f.db,17,False),"hold")
        self.assertEqual(retry(self.f.db,17),"stage")
        peer = sqlite3.connect(self.db_path)
        try:
            self.assertEqual(retry(peer,17),"replay")
            self.assertEqual(retry(peer,18),"conflict")
            self.assertEqual(retry(peer,0),"hold")
            self.assertEqual(peer.execute("SELECT count(*) FROM payment_intent").fetchone()[0],1)
        finally:
            peer.close()
        citation = pin("source@1")
        corpus = exhibits(observations(True,citation),citation)
        claim = dict(target=study_target(b"reviewed table"),citation=citation,approvedCitation=citation,subject="A",cohort="A",
                     premises=p.witnesses(corpus,{p.exhibit_pin(**w) for w in corpus}),
                     mapped=True,qualifiers=True,policy=1,current=1,benchmark=True,training=False)
        edits = [dict(citation="source@2"),dict(subject="B"),dict(premises=[]),dict(premises=[True,False]),
                 dict(mapped=False),dict(qualifiers=False),dict(current=2),dict(training=True)]
        self.assertEqual(check("assertion",[claim]+[dict(claim,**x) for x in edits]),[True]+[False]*len(edits))
        paths = [list(t) for k in range(6) for t in product([False,True],repeat=k)]
        self.assertEqual(check("support",paths),[bool(x) and False not in x for x in paths])
        spans = [[a,b] for a in range(6) for b in range(a,6)]
        pairs = list(product(spans,repeat=2))
        def compare(ab,cd):
            values = {x<=y for x in range(ab[0],ab[1]+1) for y in range(cd[0],cd[1]+1)}
            return "within" if values=={True} else "outside" if values=={False} else "indeterminate"
        self.assertEqual(check("cutoff",pairs),[compare(*r) for r in pairs])
        data = b"reviewed synthetic source"
        row = dict(doi="doi:10.test/Example",revision=1,bytes=digest(data),locator="table1",run="run-1",method="count-v1",
                   events=1,total=4,percent="25.00",unit="percent",cohort="A",subject="A")
        def calculate(**edit):
            r = dict(row,**edit)
            return p.calculation(data,r,pin(r))
        self.assertEqual(calculate()["arithmetic"],"established")
        self.assertFalse(calculate()["ready"])
        records = exhibits(observations(True,pin(row),data),pin(row))
        evidence = {p.exhibit_pin(**w) for w in records}
        accepted = p.calculation(data,row,pin(row),premises=records,admissions=evidence,
                                 qualifiers=True,policy=1,current=1)
        self.assertTrue(accepted["ready"])
        self.assertEqual(calculate()["replicated"],"unknown")
        self.assertFalse(calculate()["training"])
        self.assertEqual(calculate(percent="24.99")["arithmetic"],"refuted")
        for change in (dict(cohort="B"),dict(total=0),dict(unit="count")):
            self.assertEqual(calculate(**change)["arithmetic"],"indeterminate")
        self.assertEqual(p.calculation(data,row,pin("citation"))["arithmetic"],"indeterminate")
        self.assertRaises(ValueError,p.calculation,b"new",row,pin(row))
        cases = list(product(range(5),range(5),range(10)))
        self.assertEqual(check("union",[[a,[b,n]] for a,b,n in cases]),
                         [n in {a+b-i for i in range(min(a,b)+1)} for a,b,n in cases])
        chain = p.exhibit([],profile,data,"custodian",None)
        self.assertRaises(ValueError,p.exhibit,chain,profile,data,"reviewer",None)
        chain = p.exhibit(chain,profile,b"abstract","reviewer",pin(chain[-1]))
        grant = pin([profile,"reviewer",chain])
        self.assertTrue(p.export(chain,profile,"reviewer",grant)["redacted"])
        self.assertRaises(ValueError,p.export,chain[::-1],profile,"reviewer",grant)
        def chart(period=(1,4),f=p.FACTS,adverse=None,refs=None):
            target = practice_target()
            scope = p.prior_scope(target,["A"],["B"],period,4)
            bodies = observations(False,scope)
            facts = exhibits({k:bodies[k] for k in f},scope)
            return p.dossier(["A"],["B"],refs or [["A"],["B"]],period,4,facts,adverse or [],
                             target=target,admissions={p.exhibit_pin(**w) for w in facts})
        self.assertTrue(chart()["ready"])
        self.assertFalse(chart()["single"])
        self.assertTrue(chart(refs=[["B","A"]])["single"])
        self.assertFalse(chart(f=[])["ready"])
        self.assertFalse(chart(adverse=["objection"])["ready"])
        for k in p.FACTS:
            self.assertEqual(chart(f=[i for i in p.FACTS if i!=k])["missing"],[k])
        self.assertEqual(chart((3,6))["timing"],"indeterminate")
        self.assertEqual(chart((6,7))["timing"],"outside")
        self.assertEqual(chart()["action"],"hold")
        cfg = dict(avatar="fixture",controller=1,physics=2,render=1,adapter=1,rig=1,method="frame")
        cmd = dict(intended=20,observed=21,tolerance=1,bound=21,delay=2,deadline=2)
        samples = [cmd,dict(cmd,delay=3),dict(cmd,bound=20),dict(cmd,observed=18)]
        motion = p.trace(pin(cfg),cfg,samples)
        self.assertEqual(motion["samples"],[True,False,False,False])
        for k in cfg:
            self.assertFalse(p.trace(pin(cfg),dict(cfg,**{k:"new"}),[cmd])["samples"][0])
        return dict(dossier=chart(),research=accepted,motion=motion,invoiceCases=2187,unionCases=len(cases))

if __name__=="__main__":
    fixtures.SOURCE = Path(sys.argv[1])
    out = Path(sys.argv[2])
    out.mkdir(exist_ok=True,parents=True)
    for profile in PROFILES:
        case = Run()
        try:
            result = case.session(profile,p.workflow())
            case.egress()
            case.assets()
            case.leases()
            result.update(inquiry=case.inquiry(profile),packets=case.packets(profile))
            result["latencyNs"].update(case.measure())
            (out/(profile+".json")).write_bytes(encode(result))
            print(profile,"passed",flush=True)
        finally:
            case.doCleanups()
