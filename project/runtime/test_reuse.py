"""Exercise guarded local reuse eligibility. No provider, cached state or dispatch."""
import json
from pathlib import Path
import sys

from continuation import CORE, check, pin
from records import require
from test_correspondence import fixture


def exercise(profile):
    research = profile == "research"
    scope, bodies, packet, _ = fixture(research)
    current = packet(bodies)

    def basis(row):
        ws = row["claim"]["premises"] if research else row["facts"]
        return [[w["kind"], w["digest"]] for w in ws]

    key = {k:pin([profile, k]) for k in
           ("tenant","purpose","policy","runtime","model","tokenizer","tokens","manifest")}
    key["epoch"] = 4
    hand = dict(expected=key["manifest"],actual=key["manifest"],mandatory=list(CORE),retained=list(CORE),
                known=True,lineageOK=True,skill=True,consent=True,receiver=True,grant=True,now=8,expiry=12)
    request = dict(stored=key,live=key,handshake=hand,profile=profile,scope=scope,exhibits=basis(current),
                   expires=10,guarded=True,reuseGrant=True)
    cases = {}

    def reject(reason, row=current, **edits):
        cases[reason] = [dict(request, **edits), row]

    for field in key:
        value = 5 if field == "epoch" else pin("changed")
        reject(field, live=dict(key, **{field:value}))
    for field in ("grant","consent","lineageOK","known","skill","receiver"):
        reject(field, handshake=dict(hand, **{field:False}))
    reject("expired entry", handshake=dict(hand, now=10))
    reject("expired resume", handshake=dict(hand, expiry=8))
    reject("missing correction", handshake=dict(hand, retained=[k for k in CORE if k!="correction"]))
    reject("unrelated handshake", handshake=dict(hand, actual=pin("other"),expected=pin("other")))
    reject("scope", scope=pin("other"))
    reject("wrong profile", profile="prior-use" if research else "research")
    reject("no separate grant", reuseGrant=False)
    reject("unguarded", guarded=False)
    malformed = dict(key, tokens="")
    reject("empty token pin", stored=malformed, live=malformed)
    reject("incomplete basis", exhibits=basis(current)[:-1])
    for idx, (kind, _) in enumerate(basis(current)):
        old = basis(current)
        old[idx][1] = pin("prior revision")
        reject("changed "+kind, exhibits=old)
    role = "patient-result" if research else "observation"
    wrong = packet({**bodies, role:dict(bodies[role], subject="another")})
    # The changed pin is present on BOTH sides. The actual evidence must still pass review.
    reject("matching pins but wrong exhibit", row=wrong, exhibits=basis(wrong))
    reject("malformed review", row={})
    rows = list(cases.values()) + [[request,current]]
    answers = check("reuse-"+profile, rows)
    for reason, answer in zip(cases,answers[:-1],strict=True):
        require(answer is False, "unexpected eligibility for "+reason)
    require(answers[-1] is True, "matching context failed")
    return dict(eligible=1,rejected=list(cases),providerInvoked=False)


if __name__ == "__main__":
    results = {k:exercise(k) for k in ("research","prior-use")}
    Path(sys.argv[1]).write_bytes((json.dumps(results,indent=2)+"\n").encode())
    for profile, result in results.items():
        print(profile,len(result["rejected"]),"unsafe reuse requests rejected")
