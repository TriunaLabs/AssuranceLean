"""Optional arithmetic worker. Input is a JSON array of [operation, operands] only."""
from decimal import Decimal
from fractions import Fraction as F
import json
import math
import re
import sys
from scipy import special as sp


def width(token):
    return F(10) ** Decimal(token).as_tuple().exponent / 2


def classify(row, scale):
    spans = {}
    for key in ("w", "h", "b", "sw", "sh", "sb"):
        val = row[key]
        div = 100 if key.endswith("h") and row["height_unit"] == "cm" else 1
        spans[key] = [(F(val) + sign * scale * width(val)) / div for sign in (-1, 1)]
    mass, upper = spans["w"]
    height, tall = spans["h"]
    low, high = spans["b"]
    if min(height, mass, low) <= 0 or int(row["n"]) <= 1:
        raise ValueError("undefined")
    scatter = spans["sh"][1]
    if high * (tall * mass + scatter * spans["sw"][1]) ** 2 < mass**3:
        return "low"
    if low * height**2 > upper + 2 * tall * scatter * spans["sb"][1]:
        return "high"
    return "not_ruled_out"


def probability(test, sides):
    test = re.sub(r"^(X\^2\(\d+),\s*N\s*=\s*\d+\)", r"\1)", test)
    m = re.fullmatch(r"(F|t|X\^2|r)\(([\d., ]+)\)\s*=\s*(-?[\d.]+)", test)
    if not m:
        return None
    kind, degrees, token = m.groups()
    df, *other = map(float, degrees.split(","))
    def tail(x):
        if kind == "r":
            return sp.betainc(df / 2, .5, 1 - x*x)
        if kind == "F":
            return sp.fdtrc(df, other[0], x)
        if kind == "t":
            return sp.stdtr(df, -x) * (1 if sides == "1" else 2)
        return sp.gammaincc(df/2, x/2)
    x, dx = abs(F(token)), width(token)
    return [float(tail(float(max(0, z)))) for z in (x, x+dx, x-dx)]


def replication(d):
    base = probability(d["original_test"], d["tails"])
    again = probability(d["repeat_test"], d["repeat_tails"])
    status = "No comparable p"
    match = re.fullmatch(r"(<)?([\d.]+)", d["original_p"])
    if base and match:
        less, token = match.groups()
        v, w = float(token), float(width(token))
        _, lo, hi = base
        if less:
            status = "Compatible" if hi < v else "Mismatch" if lo >= v else "Rounding sensitive"
        else:
            status = "Mismatch" if lo > v+w or hi < v-w else "Compatible"
    def display(p):
        return None if p is None else (p[0] or "underflow")
    return dict(original_check=status, original_p=display(base), repeat_p=display(again),
                repeat_met=None if again is None else again[0] < .05 and d["direction"] == "same")


def correlations(rows):
    ps = sorted(F(r["case_p"]) for r in rows if r["family"] != "matrix")
    n = len(ps)
    def hits(field):
        if all(r[field] for r in rows):
            return sum(F(r["reported"]) == round(F(r[field]), int(r["decimals"])) for r in rows)
    first = next((i for i,p in enumerate(ps) if 20*p*(n-i) > 1), n)
    return dict(pairs=len(rows), patient_matches=hits("case_r"), pooled_matches=hits("pool_r"),
                family_size=n, patient_holm=first, patient_nominal=sum(20*p < 1 for p in ps))


def calc(op, d):
    if op in {"ambiguous", "insufficient"}:
        return dict(reason=op, value=None)
    if op == "replication_pair":
        return replication(d)
    if op == "coefficient_summary":
        return correlations(d["pairs"])
    if op == "bmi_bounds":
        return {str(k): [classify(row,k) for row in d["groups"]] for k in (1,2)}
    if op == "risk_counts":
        x, y = [100 * F(d[a]) / F(d["n"+a]) for a in "ab"]
        return list(map(float, (x,y,x-y)))
    if op == "percent":
        return float(F(d["events"])*100/F(d["total"]))
    if op == "union":
        lo, hi = max(d["a"],d["b"]), d["a"] + d["b"]
        return dict(minimum=lo, maximum=hi, corrected_count=None, feasible=lo <= d["reported"] <= hi)
    if op == "difference":
        return float(F(d["left"])-F(d["right"]))
    if op == "magnitudes":
        return [abs(float(F(r["a"])-F(r["b"]))) for r in d["rows"]]
    if op == "rho_t":
        return [float(sp.betainc((n-2)/2, .5, 1-float(d["rho"])**2)) for n in d["sizes"]]
    if op == "containment":
        return F(d["estimate"]) >= F(d["lo"]) and F(d["estimate"]) <= F(d["hi"])
    if op == "sum_lines":
        return sum(d["sizes"])
    if op == "energy":
        p = 150000000000000 * F(d["p"])
        return [float(round(p/h,3)) for h in (F(d["N"])/F(d["V"]), F(d["density"]))]
    if op == "pearson":
        a = d["table"]
        cols = list(map(sum, zip(*a, strict=True)))
        x = sum((z - e)**2/e for row in a for z,c in zip(row,cols)
                for e in [sum(row)*c/sum(cols)])
        return float(sp.gammaincc((len(a)-1)*(len(cols)-1)/2,x/2))
    if op == "ci_halfwidth":
        n = d["n"]
        return float(sp.stdtrit(2*n-2,.975)*math.sqrt((float(d["sd1"])**2+float(d["sd2"])**2)/n))
    if op == "anova_equal":
        xs = list(map(float,d["means"]))
        k, n = len(xs), d["n"]
        variance = sum((x-sum(xs)/k)**2 for x in xs)/(k-1)
        return float(sp.fdtrc(k-1,k*(n-1),n*k*variance/sum(float(s)**2 for s in d["sd"])))
    v = list(map(float,d["values"]))
    x, y = v[:2]
    if op == "separation":
        a = x*math.sqrt(2.5)/math.cos(math.radians(y))
        return math.degrees(2*(math.asin(a/v[2])-math.asin(a/v[3])))
    return {"growth": lambda: 100*(y-x)/x, "hypot": lambda: math.hypot(*v),
            "gain": lambda: x*math.prod(v[2:4])/(y*v[4]), "dwell": lambda: math.prod(v[:3]),
            "shift": lambda: sum(b-a for a,b in zip(v[:5],v[5:]))/5,
            "decades": lambda: math.log10(max(v))-math.log10(min(v)),
            "solid_angle": lambda: x/y**2,
            "aspect": lambda: math.prod(v[:3])/math.prod(v[3:5])}[op]()


if __name__ == "__main__":
    json.dump([calc(*pair) for pair in json.load(sys.stdin)], sys.stdout, allow_nan=False)
