"""Exercise the public service against signed, isolated payment and deployment fixtures."""
from concurrent.futures import ThreadPoolExecutor
from contextlib import closing
import copy
from pathlib import Path
import sqlite3
import tempfile
import unittest

from securesystemslib.dsse import Envelope
from securesystemslib.signer import CryptoSigner
from securesystemslib.exceptions import VerificationError
from authority import Runtime
import documents as d
from records import digest, encode

class Fixture(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.base = Path(self.tmp.name)
        self.keys = {r:CryptoSigner.generate_ed25519() for r in ("authority","issuer","service","ci")}
        self.roots = {"keys": {r:{"id":k.public_key.keyid,"key":k.public_key.to_dict()} for r,k in self.keys.items()}}
        self.now = 100
        self.db = self.base / "store.db"
        self.rt = Runtime(self.db,self.roots,clock=lambda:self.now)
        self.rt.initialize()
        self.artifact = self.base / "artifact"
        self.artifact.write_bytes(b"release A")
        self.scope = dict(tenant="acme", artifact=digest(self.artifact.read_bytes()),policy=d.POLICY,state="approved")
        self.target = dict(scope=self.scope,subject="order-1",worker="worker-1",environment="prod")
        self.grant = dict(id="G",target=self.target,window=dict(start=100,expiry=190),effects=["rollout","charge","audit"])
        self.claim = dict(id="C",scope=self.scope,window=dict(start=90,expiry=180),suite="release",passed=True)
        self.head = dict(tenant="acme",policy=d.POLICY,state="approved",revision=1,previous=None,
                         window=dict(start=90,expiry=200),revoked=[],grants={},evidence={})
        self.head["grants"]["G"] = self.sign("issuer",d.GRANT,self.grant)
        self.head["evidence"]["C"] = self.attest(self.claim)
        self.last = self.publish()
        self.body = dict(id="a1",target=self.target,operation="deployment",grant="G",ci="C",authorized=True,encrypted=True)

    def sign(self,role,media,body):
        env = Envelope(encode(body),media,{})
        env.sign(self.keys[role])
        return env.to_dict()

    def attest(self,claim):
        return self.sign("ci",d.CI,{"_type":"https://in-toto.io/Statement/v1","predicateType":d.PREDICATE,
            "subject":[{"name":"A","digest":{"sha256":claim["scope"]["artifact"]}}],"predicate":claim})

    def publish(self):
        env = self.sign("authority",d.HEAD,self.head)
        self.changed = self.rt.publish(env)
        return env

    def advance(self):
        self.head.update(previous=digest(encode(self.last)),revision=self.head["revision"]+1)
        self.last = self.publish()
        return self.changed

    def req(self,**kwargs):
        return self.sign("service",d.REQUEST,dict(self.body,**kwargs))

    def rows(self,sql,args=()):
        with closing(sqlite3.connect(self.db)) as db:
            return db.execute(sql,args).fetchall()

    def counts(self):
        return [self.rows("SELECT count(*) FROM "+t)[0][0] for t in ("charges","audits","rollouts")]

    def test_deployment_and_payment_all_boundaries(self):
        deploy = self.rt.execute(self.req(),self.artifact)
        pay = self.req(id="a2",operation="payment")
        receipt = self.rt.execute(pay,self.artifact)
        self.assertEqual(self.rt.execute(pay,self.artifact),receipt)
        self.assertEqual(self.counts(),[1,1,1])
        for proof in [*deploy["effects"],*receipt["effects"]]:
            self.assertEqual(proof["target"],self.target)
            self.assertEqual(proof["revision"],1)
            self.assertEqual(proof["theorem"],"AssuranceRuntime.plan_iff")
            self.assertIn("doc:"+digest(encode(self.head["evidence"]["C"])),proof["dependencies"])
        self.assertEqual([p["effect"] for p in receipt["effects"]],["charge","audit"])

    def test_selective_ci_replacement_and_renewal(self):
        self.head["evidence"]["C2"]=self.attest(dict(self.claim,id="C2"))
        self.advance()
        a, b = self.req(), self.req(id="b",ci="C2")
        for req in (a,b): self.assertEqual(self.rt.prepare(req)["decision"],"allowed")
        self.head["evidence"]["C"]=self.attest(dict(self.claim,passed=False))
        self.assertEqual(self.advance(),["a1"])
        self.assertEqual(self.rows("SELECT id,decision FROM jobs ORDER BY id"),[("a1","guard denied"),("b","allowed")])
        self.assertEqual(self.rt.execute(b,self.artifact)["decision"],"allowed")
        self.head["evidence"]["C"]=self.attest(self.claim)
        self.assertEqual(self.advance(),["a1"])
        self.assertEqual(self.rt.prepare(a)["decision"],"allowed")

    def test_revoked_grant_and_selective_replacement(self):
        a=self.req()
        self.rt.prepare(a)
        ci_hash=digest(encode(self.head["evidence"]["C"]))
        self.head["revoked"].append("doc:"+digest(encode(self.head["grants"]["G"])))
        self.assertEqual(self.advance(),["a1"])
        self.assertEqual(self.rt.prepare(a)["decision"],"revoked")
        self.head["grants"]["G"]=self.sign("issuer",d.GRANT,dict(self.grant,window=dict(start=99,expiry=195)))
        self.advance()
        self.assertEqual(self.rt.prepare(a)["decision"],"allowed")
        self.assertEqual(digest(encode(self.head["evidence"]["C"])),ci_hash)

    def check_revoked_role(self, role):
        self.head["revoked"].append("key:"+self.roots["keys"][role]["id"])
        self.advance()
        self.assertEqual(self.rt.execute(self.req(),self.artifact)["decision"],"revoked")
        self.assertEqual(self.counts(),[0,0,0])

    def test_service_revocation(self):
        self.check_revoked_role("service")

    def test_ci_revocation(self):
        self.check_revoked_role("ci")

    def test_issuer_revocation(self):
        self.check_revoked_role("issuer")

    def test_request_revoked_after_prepare_even_after_restart(self):
        a=self.req()
        self.assertEqual(self.rt.prepare(a)["decision"],"allowed")
        self.head["revoked"].append("doc:"+digest(encode(a)))
        self.advance()
        self.rt=Runtime(self.db,self.roots,lambda:101)
        self.assertEqual(self.rt.execute(a,self.artifact)["decision"],"revoked")
        self.assertEqual(self.counts(),[0,0,0])

    def test_unsupported_policy_and_state_updates(self):
        a=self.req()
        self.rt.prepare(a)
        self.head["state"]="quarantined"
        self.assertEqual(self.advance(),["a1"])
        self.assertEqual(self.rt.prepare(a)["decision"],"guard denied")
        self.head.update(state="approved",policy="uninstalled/version")
        self.advance()
        self.assertEqual(self.rt.execute(a,self.artifact)["decision"],"unsupported policy")
        self.assertEqual(self.counts(),[0,0,0])

    def test_revocation_rollback_and_untrusted_updates(self):
        old=self.last
        self.head["revoked"]=["key:"+self.roots["keys"]["ci"]["id"]]
        self.advance()
        self.assertEqual(self.rt.publish(self.last),[])
        with self.assertRaisesRegex(ValueError,"history mismatch"): self.rt.publish(old)
        self.head.update(revision=3,previous=digest(encode(self.last)),revoked=[])
        with self.assertRaisesRegex(ValueError,"revocation rollback"): self.publish()
        with self.assertRaises(VerificationError): self.rt.publish(self.sign("service",d.HEAD,self.head))
        self.assertEqual(self.rows("SELECT revision FROM heads"),[(2,)])

    def test_missing_evidence_then_published(self):
        req=self.req(ci="later")
        self.assertEqual(self.rt.prepare(req)["decision"],"missing evidence")
        self.head["evidence"]["later"]=self.attest(dict(self.claim,id="later"))
        self.assertEqual(self.advance(),["a1"])
        self.assertEqual(self.rt.prepare(req)["decision"],"allowed")

    def test_role_confusion_and_ci_subject(self):
        with self.assertRaises(VerificationError): self.rt.prepare(self.sign("issuer",d.REQUEST,self.body))
        bad=copy.deepcopy(self.head)
        bad["grants"]["G"]=self.sign("ci",d.GRANT,self.grant)
        with self.assertRaises(VerificationError): self.rt.publish(self.sign("authority",d.HEAD,bad))
        bad["grants"]=self.head["grants"]
        bad["evidence"]["C"]=self.sign("ci",d.CI,{"_type":"https://in-toto.io/Statement/v1",
            "predicateType":d.PREDICATE,"subject":[{"digest":{"sha256":"0"*64}}],"predicate":self.claim})
        with self.assertRaisesRegex(ValueError,"CI subject mismatch"): self.rt.publish(self.sign("authority",d.HEAD,bad))
        self.assertEqual(self.counts(),[0,0,0])

    def test_artifact_and_cross_scope_denials(self):
        self.artifact.write_bytes(b"B")
        with self.assertRaisesRegex(ValueError,"artifact bytes mismatch"):self.rt.execute(self.req(),self.artifact)
        self.artifact.write_bytes(b"release A")
        t=copy.deepcopy(self.target)
        for key,val in [("worker","intruder"),("subject","order-2"),("environment","dev")]:
            self.assertEqual(self.rt.prepare(self.req(id=key,target=dict(t,**{key:val})))["decision"],"guard denied")
        for key,val in [("policy","old"),("state","retired"),("artifact","0"*64)]:
            self.assertEqual(self.rt.prepare(self.req(id=key,target=dict(t,scope=dict(self.scope,**{key:val}))))["decision"],"guard denied")
        other=dict(t,scope=dict(self.scope,tenant="other"))
        with self.assertRaisesRegex(ValueError,"missing trusted authority head"): self.rt.prepare(self.req(target=other))
        self.assertEqual(self.counts(),[0,0,0])

    def test_half_open_time_and_stale_feed(self):
        self.assertEqual(self.rt.prepare(self.req())["decision"],"allowed")
        self.now=180
        self.assertEqual(self.rt.prepare(self.req())["decision"],"guard denied")
        self.now=200
        self.assertEqual(self.rt.execute(self.req(),self.artifact)["decision"],"guard denied")
        self.now=110
        with self.assertRaisesRegex(ValueError,"clock moved backwards"): self.rt.prepare(self.req(id="new"))

    def test_feed_expires_independently(self):
        self.head["window"]=dict(start=90,expiry=110)
        self.advance()
        a=self.req()
        self.assertEqual(self.rt.prepare(a)["decision"],"allowed")
        self.now=110
        self.assertEqual(self.rt.execute(a,self.artifact)["decision"],"guard denied")
        self.assertEqual(self.counts(),[0,0,0])

    def test_grant_start_expiry_and_removal(self):
        self.head["grants"]["G"]=self.sign("issuer",d.GRANT,dict(self.grant,window=dict(start=102,expiry=104)))
        self.advance()
        a=self.req()
        self.assertEqual(self.rt.prepare(a)["decision"],"guard denied")
        self.now=102
        self.assertEqual(self.rt.prepare(a)["decision"],"allowed")
        self.now=104
        self.assertEqual(self.rt.prepare(a)["decision"],"guard denied")
        del self.head["grants"]["G"]
        self.assertEqual(self.advance(),["a1"])
        self.assertEqual(self.rt.prepare(a)["decision"],"missing evidence")

    def test_audit_capability_and_payment_preconditions(self):
        self.head["grants"]["G"]=self.sign("issuer",d.GRANT,dict(self.grant,effects=["charge"]))
        self.advance()
        self.assertEqual(self.rt.execute(self.req(operation="payment"),self.artifact)["decision"],"guard denied")
        self.head["grants"]["G"]=self.sign("issuer",d.GRANT,self.grant)
        self.advance()
        for flag in ("authorized","encrypted"):
            self.assertEqual(self.rt.execute(self.req(operation="payment",id=flag,**{flag:False}),self.artifact)["decision"],"guard denied")
        self.assertEqual(self.counts(),[0,0,0])

    def test_expiry_between_charge_and_audit_rolls_back(self):
        payment=self.req(operation="payment")
        self.rt.prepare(payment)
        instants=iter([178,179,179,180])
        self.rt.clock=lambda:next(instants)
        with self.assertRaisesRegex(ValueError,"effect denied at boundary"):
            self.rt.execute(payment,self.artifact)
        self.assertEqual(self.counts(),[0,0,0])

    def test_deadline_during_native_evaluation(self):
        instants=iter([100,179,180])
        self.rt.clock=lambda:next(instants)
        with self.assertRaisesRegex(ValueError,"validity elapsed during evaluation"):
            self.rt.execute(self.req(),self.artifact)
        self.assertEqual(self.counts(),[0,0,0])

    def test_immutable_attempt_and_concurrent_once(self):
        req=self.req()
        with ThreadPoolExecutor(2) as pool:
            receipts=list(pool.map(lambda _:self.rt.execute(req,self.artifact),range(2)))
        self.assertEqual(receipts[0],receipts[1])
        with self.assertRaisesRegex(ValueError,"attempt ID conflict"): self.rt.prepare(self.req(ci="changed"))
        self.assertEqual(self.counts(),[0,0,1])

    def test_revoked_authority_cannot_issue_or_mediate(self):
        a=self.req()
        self.rt.prepare(a)
        self.head["revoked"]=["key:"+self.roots["keys"]["authority"]["id"]]
        self.assertEqual(self.advance(),["a1"])
        self.assertEqual(self.rt.execute(a,self.artifact)["decision"],"revoked")
        with self.assertRaisesRegex(ValueError,"authority signer revoked"): self.advance()
        self.assertEqual(self.counts(),[0,0,0])

    def test_record_identity_requires_canonical_signed_envelope(self):
        a = self.req()
        self.head["revoked"].append("doc:"+digest(encode(a)))
        self.advance()
        for invalid in (dict(a, annotation="extra"), dict(a, signatures=a["signatures"]*2),
                        dict(a, payload=a["payload"]+"\n")):
            with self.assertRaises(ValueError):
                self.rt.execute(invalid,self.artifact)
        self.assertEqual(self.rt.execute(a,self.artifact)["decision"],"revoked")
        self.assertEqual(self.counts(),[0,0,0])

    def test_bootstrap_pins_trust(self):
        bad=copy.deepcopy(self.roots)
        bad["keys"]["ci"]=self.roots["keys"]["issuer"]
        another=Runtime(self.db,bad,lambda:100)
        with self.assertRaisesRegex(ValueError,"untrusted runtime configuration"): another.initialize()

    def test_bootstrap_requires_distinct_role_keys(self):
        bad=copy.deepcopy(self.roots)
        bad["keys"]["ci"]["key"]=bad["keys"]["issuer"]["key"]
        with self.assertRaisesRegex(ValueError,"distinct keys"):
            Runtime(self.base/"uninitialized.db",bad).initialize()

if __name__=="__main__":
    unittest.main(verbosity=2)

