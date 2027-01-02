"""Signed AL-03 and AL-07 replay on two connections to the same local store."""
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import sys
from unittest.mock import patch

import context_broker as cb
from continuation import check, pin
from demo_revalidation import sign
from profiles import workflow
from records import encode
from test_context import Run
from test_correspondence import fixture
import test_selective

STEPS = ("build","restore","dispatch","finish")
PHASES = ("built","restored","running","accepted")


class Scenario(Run):
    def start(self, profile, db, invoice):
        self.env, _, _, self.bundle, _, _, self.sign_doc = self.bootstrap(profile, invoice, db)
        self.admin.accept(*self.bundle())
        self.profile = profile
        f = self.f
        research = profile == "research"
        self.scope, self.bodies, self.packet, _ = fixture(research)
        if research:
            roles = dict(population=f.fixed[0], method=f.fixed[1], mapping=f.mapping,
                         coverage=f.coverage, review=f.review, **{"patient-result":f.primary})
        else:
            roles = dict(requirements=f.mapping, source=f.fixed[0], build=f.fixed[0],
                         deployment=f.fixed[1], execution=f.primary, transaction=f.fixed[2],
                         observation=f.primary)
        self.live = dict(review=self.packet(self.bodies), sources={k:pin(v.wire()) for k,v in roles.items()},
                         runtime={k:pin([profile,k]) for k in cb.RUNTIME}, tokens=[11,12,13],
                         allowed=True, head=f.ledger.checkpoint()["head"])
        self.broker = cb.Broker(self.worker,lambda:self.live)

    def permit(self, name, expires=16):
        return self.sign_doc(self.broker.proposal(name,expires),"authority",cb.REUSE)

    def stage(self, permit, step, expected):
        answer = self.broker.step(permit,step)
        self.assertEqual(answer["phase"],expected,(self.profile,step,answer))
        self.assertEqual(answer["action"],"hold")
        return answer["phase"]

    def prepare(self, name, count, expires=16):
        permit = self.permit(name,expires)
        for index in range(count):
            self.stage(permit,STEPS[index],PHASES[index])
        return permit

    def hazards(self):
        no = "quarantined"
        expired = self.permit("expiry",11)
        original = cb.one
        with patch.object(cb,"one",wraps=original) as gate:
            self.stage(expired,"build","built")
            mode, (boundary, review) = gate.call_args.args
        self.source_controls(mode,boundary,review)
        self.f.clock = 11
        self.stage(expired,"restore",no)
        out_of_order = self.prepare("skip",1)
        self.stage(out_of_order,"finish",no)
        self.assertRaises(ValueError,self.broker.step,out_of_order,"restore")
        pending = self.prepare("during-check",2)
        def revoke(*args):
            result = original(*args)
            self.live["allowed"] = False
            return result
        with patch.object(cb,"one",revoke):
            self.assertEqual(self.broker.step(pending,"dispatch")["reason"],"changed-during-check")
        self.stage(self.permit("revoked"),"build",no)
        self.live["allowed"] = True
        p = self.prepare("runtime",1)
        self.live["runtime"]["adapter"] = pin("new")
        self.stage(p,"restore",no)
        p = self.prepare("epoch",2)
        self.env["epoch"] = 0
        self.stage(p,"dispatch",no)
        self.env["epoch"] = 1
        p = self.prepare("lost",1)
        self.broker.vaults[pin("lost")].erase()
        self.stage(p,"restore",no)
        prior = self.live["review"]
        role = "mapping" if self.profile == "research" else "observation"
        self.live["review"] = self.packet({**self.bodies,role:dict(self.bodies[role],subject="unrelated")})
        self.stage(self.permit("wrong"),"build",no)
        self.live["review"] = prior
        p = self.prepare("altered-result",3)
        self.broker.pending[pin("altered-result")] = pin("wrong result")
        self.stage(p,"finish",no)
        self.assertFalse(self.broker.vaults)
        self.assertFalse(self.broker.pending)

    def source_controls(self, mode, boundary, review):
        # Isolate the Lean source predicate with every other check held fixed.
        ref = boundary["links"][0][1]
        events = boundary["events"]
        cases = [(boundary,"built"),(dict(boundary,links=boundary["links"][1:]),"quarantined")]
        for kind,start,expiry,expected in (
                ("challenge",10,11,"quarantined"),("retire",10,0,"quarantined"),
                ("challenge",9,10,"built"),("retire",11,0,"built"),("unknown",11,0,"quarantined")):
            event = dict(kind=kind,start=start,expiry=expiry,ref=ref)
            cases.append((dict(boundary,events=events+[event]),expected))
        cases.append((dict(boundary,events=[e for e in events if e["ref"]!=ref]),"quarantined"))
        self.assertEqual(check(mode,[[b,review] for b,_ in cases]),[v for _,v in cases])
        self.controls = len(cases)

    def change(self, other):
        f, research = self.f, self.profile == "research"
        # Cover every boundary with a distinct signed attempt in the same generation.
        attempts = [self.prepare("interrupt"+str(i),i) for i in range(4)]
        self.assertIn(pin("interrupt3"),self.broker.pending)
        control = other.prepare("unrelated",3)
        affected = f.mapping if research else f.primary
        reason = "Correction to cohort mapping" if research else "Observer withdrew the execution record"
        # The withdrawal covers the entire remaining lifetime of this observation.
        notice = sign(f.keys,"challenge","change",affected,11,expiry=12 if research else 20,reason=reason)
        self.admin.changes(encode(notice),self.live["head"])
        self.assertFalse(self.worker.snapshot()["fresh"])
        blocked = {step:self.stage(p,step,"quarantined") for step,p in zip(STEPS,attempts,strict=True)}
        self.assertFalse(self.broker.vaults)
        self.assertFalse(self.broker.pending)
        self.assertEqual(f.ledger.monitor.step(),"PUBLISHED")
        published = f.ledger.monitor.latest()
        self.assertEqual(published["ready"][f.target],not research)
        self.assertTrue(other.worker.snapshot()["fresh"])
        unaffected = other.stage(control,"finish","accepted")
        if research:
            f.clock = 12
            f.ledger.monitor.enable()
        self.live["head"] = f.ledger.checkpoint()["head"]
        self.admin.withdraw()
        self.admin.accept(*self.bundle())
        if not research:
            # A new continuation and a ready backup route still cannot use the old source.
            self.stage(self.permit("old-source"),"build","quarantined")
            for role in ("execution","observation"):
                self.live["sources"][role] = pin(f.backup.wire())
        self.assertRaises(ValueError,self.broker.step,attempts[3],"finish")
        permit = self.prepare("renewed",3)
        renewed = self.stage(permit,"finish","accepted")
        journal = [e for e in self.worker._load() if e["kind"]=="context-reuse"]
        for e in journal:
            self.assertEqual(e["result"] is not None,e["phase"]=="accepted")
        self.assertRaises(ValueError,self.broker.step,permit,"finish")
        self.assertFalse(self.broker.vaults)
        self.assertEqual(self.rows(),0)
        return dict(change=reason, affected=blocked, unrelated=other.profile,
                    unrelatedResult=unaffected,targetReadyAfterPublication=published["ready"][f.target],
                    freshReview=renewed,sourceChecks=self.controls,externalDelivery=False)


def main(source, out):
    test_selective.SOURCE = source
    invoice = workflow()
    with TemporaryDirectory() as folder:
        db = str(Path(folder)/"shared.sqlite")
        a,b = Scenario(),Scenario()
        try:
            a.start("research",db,invoice)
            b.start("prior-use",db,invoice)
            for case in (a,b):
                case.hazards()
            results = {"research":a.change(b),"prior-use":b.change(a)}
            out.write_bytes((json.dumps(results,indent=2)+"\n").encode())
            print("Both signed context broker replays passed")
        finally:
            b.doCleanups()
            a.doCleanups()


if __name__=="__main__":
    main(Path(sys.argv[1]),Path(sys.argv[2]))
