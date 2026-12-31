"""Finite catalog, source-keyed observations and prospective questions. No model calls."""
from itertools import combinations, product
from fractions import Fraction
from continuation import pin, check, one
from records import require


def catalog(models, questions, target):
    require(0 < len(models) <= 16 and len(questions) <= 9 and len(set(questions)) == len(questions)
            and all(type(q) is int and 0 <= q < len(target) for q in questions)
            and all(len(m) == len(target) and all(type(b) is bool for b in m) for m in [target,*models])
            and len(set(map(tuple,models))) == len(models), "unsupported catalog")
    result = one("catalog", dict(models=models, questions=questions, target=target))
    def key(m, qs):
        return tuple(m[q] for q in qs)
    def shortest(test):
        for n in range(len(questions)+1):
            valid = [list(qs) for qs in combinations(questions,n) if test(qs)]
            if valid:
                return sorted(valid)
        return []
    def compatible(qs):
        return [m for m in models if key(m,qs)==key(target,qs)]
    require(sorted(result["teach"]) == shortest(lambda qs: compatible(qs)==[target]) and
            sorted(result["exam"]) == shortest(lambda qs: len({key(m,qs) for m in models})==len(models))
            and result["survivors"] == compatible(questions), "disputed certificate")
    return result


class Inquiry:
    def __init__(self, scope, models, costs, budget):
        require(all(type(c) is int and c > 0 for c in costs) and type(budget) is int and budget>=0,
                "invalid cost")
        self.scope, self.models, self.costs = scope, tuple(map(tuple,models)), tuple(costs)
        require(self.models and all(len(m)==len(costs) and all(type(b) is bool for b in m)
                                    for m in self.models), "invalid family")
        self.probes, self.events, self.budget = {}, [], budget

    def state(self):
        live = {}
        for key, revision, q, value, trusted in self.events:
            live[key] = (q,value,trusted)
        known = [(q,v) for q,v,ok in live.values() if ok and v is not None]
        survivors = [m for m in self.models if all(m[q]==v for q,v in known)]
        disputed = any((q, not v) in known for q,v in known)
        status = ("conflict" if disputed else "out-of-family" if not survivors else
                  "unique-in-catalog" if len(survivors)==1 else "unresolved")
        return survivors, status, len(set(q for q,_ in known))

    def freeze(self, advice=None):
        models, status, _ = self.state()
        options = []
        for q,cost in enumerate(self.costs):
            yes = sum(m[q] for m in models)
            worst = max(yes, len(models)-yes)
            if worst < len(models) and cost <= self.budget:
                options.append((Fraction(worst-len(models),cost), worst, q!=advice, q))
        if not options:
            return dict(hold=status, remaining=self.budget)
        _, worst, _, q = min(options)
        plan = dict(scope=self.scope, family=pin(self.models), basis=pin(self.events), question=q,
                    prediction=[m[q] for m in models], worst=worst, cost=self.costs[q],
                    advice=advice, followed=None if advice is None else q==advice)
        self.probes[pin(plan)] = plan["basis"]
        return plan

    def observe(self, plan, source, value, trusted=True):
        require(self.probes.get(pin(plan))==pin(self.events) and type(value) is bool
                and type(trusted) is bool and plan["cost"]<=self.budget, "uncommitted or stale")
        self.budget -= plan["cost"]
        self.events.append((source,len(self.events)+1,plan["question"],value,trusted))

    def withdraw(self, source):
        require(any(e[0]==source for e in self.events), "unknown source")
        self.events.append((source,len(self.events)+1,None,None,False))


def challenges():
    # Formal schemata only. No classification of natural language or truth of a conclusion.
    forms = {"affirm": lambda p,q,r: ([not p or q,q],p),
             "deny": lambda p,q,r: ([not p or q,not p],not q),
             "exclusive": lambda p,q,r: ([p or q],p!=q),
             "dichotomy": lambda p,q,r: ([p or q or r,not p],q),
             "generalize": lambda p,q,r: ([p],p and q),
             "equivocate": lambda p,q,r: ([p,not q or r],r),
             "assumption": lambda p,q,r: ([p],q),
             "modus-ponens": lambda p,q,r: ([not p or q,p],q)}
    samples = [(name, bits, fn(*bits)) for name,fn in forms.items() for bits in product([False,True],repeat=3)]
    verdicts = check("counterexample",[dict(premises=ps,conclusion=c) for _,_,(ps,c) in samples])
    found = {}
    for (name, bits, (ps,c)), bad in zip(samples,verdicts,strict=True):
        require(bad == (False not in ps and c is False), "witness mismatch")
        if bad:
            found.setdefault(name,bits)
    require(set(found)==set(forms)-{"modus-ponens"}, "unexpected entailment")
    return found
