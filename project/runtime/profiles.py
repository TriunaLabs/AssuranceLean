"""Technical exhibits, calculation receipts, simulated workflow and virtual traces."""
from itertools import product
from fractions import Fraction
from continuation import pin, one, check, Session
from records import digest, require
from documents import fields, nat, label
from evidence_wire import parse

# Fixture vocabulary only. Completeness and missing categories come from the compiled checker.
FACTS = ("requirements","source","build","deployment","execution","transaction","observation")
PREMISES = ("population","method","patient-result","mapping","coverage","review")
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


def exhibit_pin(kind, scope, data):
    """Pin the reviewed role and claim together with the actual exhibit bytes."""
    label(kind)
    label(scope)
    require(type(data) is bytes and data, "empty exhibit")
    return pin([kind,scope,digest(data)])


def witnesses(records, admissions):
    """The trusted reviewer supplies current pins separately from the submission.
    Never infer a missing role or collapse duplicates into a dictionary."""
    require(type(records) in (tuple,list) and len(records) <= 64, "invalid evidence list")
    require(type(admissions) in (set,frozenset), "expected admitted exhibit pins")
    rows = []
    for item in records:
        fields(item,"kind","scope","data")
        approval = exhibit_pin(**item)
        # The admitted bytes are the only source of the observed statement.
        rows.append(dict(kind=item["kind"],scope=item["scope"],digest=digest(item["data"]),
                         supported=approval in admissions,body=parse(item["data"])))
    return rows


def calculation(source, row, approved, *, premises=(), admissions=frozenset(), qualifiers=False,
                policy=None, current=None):
    fields(row,"doi","revision","bytes","locator","events","total","percent","unit","cohort","subject",
           "run","method")
    for k in ("events","total","revision"):
        nat(row[k])
    for k in ("locator","doi","subject","cohort","run","method"):
        label(row[k])
    number = Fraction(row["percent"])/100
    require(number >= 0 and row["bytes"]==digest(source), "invalid input")
    query = dict(events=row["events"], total=row["total"], numerator=number.numerator,
                 denominator=number.denominator, units=row["unit"]=="percent",
                 cohort=row["cohort"]==row["subject"], mapped=approved==pin(row))
    require(type(qualifiers) is bool and type(source) is bytes and source, "invalid observation")
    for revision in (policy,current):
        if revision is not None:
            nat(revision)
    work = row["doi"].lower().removeprefix("https://doi.org/").removeprefix("doi:")
    target = dict(work=work,source=row["bytes"],**{k:row[k] for k in
                  ("locator","revision","run","method","events","total")})
    claim = dict(target=target,citation=pin(row),approvedCitation=approved,subject=row["subject"],cohort=row["cohort"],
                 premises=witnesses(premises,admissions),mapped=query["mapped"],qualifiers=qualifiers,
                 policy=policy,current=current,benchmark=True,training=False)
    result = one("research",dict(claim=claim,calculation=query))
    require("error" not in result, "invalid research submission")
    return dict(result,work=work,
                revision=pin(row),replicated="unknown",generalizes="unknown",training=False,action="hold")


def exhibit(chain, scope, data, role, previous):
    require(previous == (pin(chain[-1]) if chain else None) and role in ("custodian","reviewer")
            and all(r["scope"]==scope for r in chain), "broken custody")
    return [*chain, dict(scope=scope,role=role,previous=previous,content=digest(data))]


def export(chain, scope, recipient, accepted):
    require(chain and recipient=="reviewer" and accepted==pin([scope,recipient,chain]), "not authorized")
    for i,r in enumerate(chain):
        require(r["scope"]==scope and r["previous"]==(pin(chain[i-1]) if i else None), "custody gap")
    return dict(scope=scope,receiver=recipient,original=pin(chain),count=len(chain),redacted=True)


def prior_scope(target, parent, child, period, cutoff):
    fields(target,"subject","operation","source","build","site","configuration","transaction",
           "tick","effect","observer")
    for key,value in target.items():
        nat(value) if key=="tick" else label(value)
    return pin(["prior-use/2",target,parent,child,period,cutoff])


def dossier(parent, child, references, period, cutoff, facts, adverse, *, target, admissions):
    keys = list(dict.fromkeys([*parent,*child]))
    require(keys and all(type(k) is str and k.strip() for k in keys), "claim mapping")
    scope = prior_scope(target,parent,child,period,cutoff)
    row = dict(target=target,limitations=keys,references=references,earliest=period[0],latest=period[1],
               cutoff=cutoff,scope=scope,facts=witnesses(facts,admissions),conflicted=bool(adverse))
    result = one("dossier",row)
    require("error" not in result, "invalid prior-use submission")
    result.update(adverse=adverse, chart=[[k for k in keys if k not in r] for r in references],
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
