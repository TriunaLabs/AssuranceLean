"""Technical exhibits, calculation receipts, simulated workflow and virtual traces."""
from itertools import product
from fractions import Fraction
from continuation import pin, one, check, Session
from records import digest, require
from documents import fields, nat, label

FACTS = ("requirements","source","build","deployment","execution","transaction","observation")
CHECKS = ("document","extraction","amount","recipient","policy","review","release")


def payment(db, scope, key, recipient, amount, approved):
    """Idempotent local payment intent only. The caller authenticates the approval."""
    from authority import serialized
    nat(amount)
    for value in (scope,key,recipient):
        label(value)
    request = pin([scope,key,recipient,amount])
    db.execute("CREATE TABLE IF NOT EXISTS payment_intent(scope TEXT, token TEXT, payload TEXT,"
               "PRIMARY KEY(scope,token))")
    with serialized(db):
        previous = db.execute("SELECT payload FROM payment_intent WHERE scope=? AND token=?",
                              (scope,key)).fetchone()
        status = one("payment",dict(prior=previous[0] if previous else None,payload=request,
                                    amount=amount,approved=approved==request))
        if status=="stage":
            db.execute("INSERT INTO payment_intent VALUES (?,?,?)",(scope,key,request))
        return status


def calculation(source, row, approved):
    fields(row,"doi","revision","bytes","locator","events","total","percent","unit","cohort","subject")
    for k in ("events","total","revision"):
        nat(row[k])
    for k in ("locator","doi","subject","cohort"):
        label(row[k])
    number = Fraction(row["percent"])/100
    require(number >= 0 and row["bytes"]==digest(source), "invalid input")
    query = dict(events=row["events"], total=row["total"], numerator=number.numerator,
                 denominator=number.denominator, units=row["unit"]=="percent",
                 cohort=row["cohort"]==row["subject"], mapped=approved==pin(row))
    result = one("research",query)
    return dict(work=row["doi"].lower().removeprefix("https://doi.org/").removeprefix("doi:"),
                revision=pin(row), arithmetic=result, replicated="unknown", generalizes="unknown",
                training=False)


def exhibit(chain, scope, data, role, previous):
    require(previous == (pin(chain[-1]) if chain else None) and role in ("custodian","reviewer")
            and all(r["scope"]==scope for r in chain), "broken custody")
    return [*chain, dict(scope=scope,role=role,previous=previous,content=digest(data))]


def export(chain, scope, recipient, accepted):
    require(chain and recipient=="reviewer" and accepted==pin([scope,recipient,chain]), "not authorized")
    for i,r in enumerate(chain):
        require(r["scope"]==scope and r["previous"]==(pin(chain[i-1]) if i else None), "custody gap")
    return dict(scope=scope,receiver=recipient,original=pin(chain),count=len(chain),redacted=True)


def dossier(parent, child, references, period, cutoff, facts, adverse):
    keys = list(dict.fromkeys([*parent,*child]))
    require(keys and all(type(k) is str and k for k in keys) and set(facts)<=set(FACTS), "claim mapping")
    missing = [k for k in FACTS if facts.get(k) is not True]
    row = dict(limitations=keys,references=references,earliest=period[0],latest=period[1],
               cutoff=cutoff,facts=[k not in missing for k in FACTS],conflicted=bool(adverse))
    result = one("dossier",row)
    result.update(missing=missing, adverse=adverse, chart=[[k for k in keys if k not in r] for r in references],
                  reviewerRequired=True, action="hold")
    return result


def invoice(matrix, policy, document):
    rows = [list(row) for row in matrix]
    answers = check("invoice",rows)
    require(answers == [row==["yes"]*len(CHECKS) for row in rows], "workflow disagreement")
    return [dict(eligible=a,packet=pin([document,policy,list(zip(CHECKS,row,strict=True))]))
            for row,a in zip(rows,answers,strict=True)]


def workflow():
    rows = list(product(("yes","no","unknown"),repeat=7))
    docs = invoice(rows,1,pin("fixture"))
    require(len(docs)==2187 and sum(x["eligible"] for x in docs)==1, "nonunique authorization")
    return docs[0]


class InvoiceSession(Session):
    """Bind the seven observed fields and live workflow revision to each staged review."""
    def __init__(self,*args, read_invoice):
        super().__init__(*args)
        self.read_invoice = read_invoice

    def _basis(self,log):
        env,stamp,base = super()._basis(log)
        row,revision,document = self.read_invoice()
        packet = invoice([row],revision,document)[0]
        return dict(env,invoice=packet),stamp,pin([base,packet])

    def _eligible(self,env,core):
        return env["invoice"]["eligible"] and env["invoice"]["packet"]==core["finding"]==env["policy"]


def trace(baseline, current, samples):
    fields(current, "avatar","controller","physics","render","adapter","rig","method")
    require(0<len(samples)<=1024, "unobserved")
    rows = [dict(x,sameRig=pin(current)==baseline) for x in samples]
    values = check("motion",rows)
    require(values == [r["sameRig"] and abs(r["observed"]-r["intended"])<=r["tolerance"]
                       and abs(r["observed"])<=r["bound"] and r["delay"]<=r["deadline"]
                       for r in rows], "telemetry disagreement")
    return dict(samples=values,observations=pin(rows),current=pin(current),physicalDispatch=False)
