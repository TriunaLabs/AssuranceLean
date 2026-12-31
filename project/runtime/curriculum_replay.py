"""Replay signed finite-catalog learning objectives over a freshly checked AL-02 proof index."""
import json
from pathlib import Path
import sys
from securesystemslib.dsse import Envelope
from securesystemslib.signer import CryptoSigner

from continuation import pin
from guarded_review import signed
from inquiry import catalog
from proof_impact import ProofIndex, LAW
from records import encode, require

MEDIA = "application/vnd.assurance.frozen-objective.v1+json"


def capsule(folder, profile):
    proofs = ProofIndex.read(folder,profile)
    require(not proofs.drift(), "stale sources")
    receipt = json.loads((folder/"receipt.json").read_bytes())
    graph = json.loads((folder/"references.json").read_bytes())
    goal = LAW+"original_safe"
    root, = [n for n in graph["nodes"] if n["name"]==goal]
    allowed = {"propext","Quot.sound","Classical.choice"}
    require(goal in proofs.roots and all(set(n["axioms"])<=allowed for n in graph["nodes"])
            and root["typeFingerprint"], "unqualified proof")
    return dict(scope=proofs.scope,proof=proofs.receipt,policy=proofs.policy,goal=goal,
                statement=root["typeFingerprint"],body=root["bodyFingerprint"],
                deps=pin(proofs.edges),inputs=pin(proofs.inputs),compiled=pin(receipt["compiled"]),
                mapping=receipt["profiles"][profile]["mapping"],mode="reuse")


def admit(raw, roots, current, registry, budget):
    proposal = signed(raw,roots,"authority",MEDIA)
    require(pin(proposal) in registry and proposal["capsule"]==current and proposal["purpose"]=="diagnose"
            and proposal["method"]=="separating-exam/1" and proposal["review"]=="approved"
            and proposal["value"] and 0 < proposal["cost"] <= budget, "unapproved objective")
    models = proposal["catalog"]
    require(1 < len(models)<=8 and len(models[0])<=6 and proposal["questions"]==list(range(len(models[0])))
            and proposal["cost"]==2**len(models[0]), "unsupported or trivial")
    result = catalog(models,proposal["questions"],models[0])
    require(result["exam"] and proposal["prediction"]==len(result["exam"][0]), "failed prediction")
    return dict(objective=pin(proposal),scope=current["scope"],proof=current["proof"],
                theoremUse="reuse",empirical="unresolved",exam=result["exam"],authority="none")


def replay(folder,profile):
    key = CryptoSigner.generate_ed25519()
    roots = {"keys":{"authority":dict(id=key.public_key.keyid,key=key.public_key.to_dict())}}
    def sign(obj):
        env = Envelope(encode(obj),MEDIA,{})
        env.sign(key)
        return encode(env.to_dict())
    current = capsule(folder,profile)
    proposal = dict(capsule=current,purpose="diagnose",review="approved",method="separating-exam/1",
                    value="Distinguish policies that coincide on a single observation",
                    catalog=[[False,False],[False,True],[True,True]],questions=[0,1],cost=4,prediction=2)
    raw = sign(proposal)
    frozen = {pin(proposal)}
    result = admit(raw,roots,current,frozen,4)
    adverse = []
    def deny(reason,doc=proposal,live=current,remaining=4,approved=False):
        try:
            admit(sign(doc),roots,live,{pin(doc)} if approved else frozen,remaining)
        except ValueError:
            adverse.append(reason)
        else:
            raise AssertionError(reason)
    deny("substitution",dict(proposal,purpose="deploy"))
    deny("budget",remaining=3)
    deny("extension",dict(proposal,method="unchecked"),approved=True)
    deny("trivial",dict(proposal,catalog=[[False,True]]),approved=True)
    deny("failed-prediction",dict(proposal,prediction=1),approved=True)
    for k in ("mapping","proof","compiled","statement","inputs","deps","policy","scope"):
        deny(k,live=dict(current,**{k:"changed"}))
    return dict(result=result,held=adverse)


if __name__=="__main__":
    records = [replay(Path(sys.argv[1]),k) for k in ("research","prior-use")]
    Path(sys.argv[2]).write_bytes(encode(records))
