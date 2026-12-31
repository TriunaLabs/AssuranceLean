"""Frozen matched cases for the repository-owned, dependency-free Rust review cell."""
from itertools import product
import os
import subprocess
import tomllib

from enterprise import PROJECT, fingerprint, lean
from documents import fields, label, sha, validate_roots
from guarded_review import signed
from records import digest, read, require

CRATE = PROJECT / "rust" / "review-cell"
STATUS = ("available", "uncertain", "received", "absent", "credited")
COMMAND = ("commit", "confirm", "reject", "compensate")
TRACE = {
    "idempotency": "durable", "atomicity": "atomic", "conservation": "conservation",
    "authorization": "entitled", "tenant": "isolated", "order": "credit_order",
    "concurrency": "one_winner", "audit": "logged", "reconciliation": "no_reopen",
    "deadline": "fenced", "measurement": "denominator", "coverage": "complete",
}


def run(*cmd, data=None):
    return subprocess.run(cmd, cwd=CRATE, input=data, capture_output=True, check=True,
                          timeout=180).stdout


def reviewed(crate, pins):
    """Allow only the closed, reviewed crate. No build scripts, extra targets or inferred contracts."""
    fields(pins, "src/main.rs", "Cargo.toml", "Cargo.lock")
    paths = list(crate.rglob("*"))
    require(not any(p.is_symlink() for p in paths) and
            {p.relative_to(crate).as_posix(): digest(p.read_bytes()) for p in paths if p.is_file()} == pins,
            "unreviewed Rust input")


PROOF_MEDIA = "application/vnd.assurance.rust-proof-report.v1+json"


def external_report(raw, roots, expected):
    """Import independently signed Verus/Creusot metadata as conditional evidence only."""
    validate_roots(roots)
    report = signed(raw, roots, "ci", PROOF_MEDIA)
    fields(report, "schema", "checker", "version", "theorem", "contract", "assumptions",
           "subset", "symbol", "source", "binary", "result", "reportDigest")
    require(report["schema"] == "rust-proof-report/1" and report["checker"] in ("Verus", "Creusot")
            and report["result"] == "checked" and type(report["assumptions"]) is list
            and fingerprint(report) == expected, "unbound report")
    for k in ("binary", "source", "reportDigest"):
        sha(report[k])
    for k in ("version", "theorem", "contract", "symbol", "subset"):
        label(report[k])
    for assumption in report["assumptions"]:
        label(assumption)
    return dict(evidence="external", independentlyReplayed=False, record=report)


def build(folder):
    pins = read(CRATE.parent / "reviewed.json")
    reviewed(CRATE, pins)
    meta = tomllib.loads((CRATE/"Cargo.toml").read_text(encoding="utf-8"))["package"]["metadata"]["assurance"]
    require(meta == dict(symbol="review_cell::transition", contract="AssuranceLib.Enterprise.step",
                         theorem="AssuranceLean.Rust.correspondence", subset="safe-sequential-cell-u16-v1"),
            "unsupported mapping")
    if any(os.getenv(k) for k in ("RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS", "RUSTC_WRAPPER",
                                  "RUSTC_WORKSPACE_WRAPPER", "RUSTC")):
        raise ValueError("unreviewed compiler override")
    args = ["--offline", "--locked", "--release", "--no-default-features"]
    run("cargo", "build", *args, "--target-dir", folder)
    reviewed(CRATE, pins)
    exe = folder / "release" / ("review-cell.exe" if os.name == "nt" else "review-cell")
    compiler = run("rustc", "-Vv").decode() + run("cargo", "--version").decode()
    pins = dict(compiler=fingerprint(compiler), features=fingerprint(args), binary=digest(exe.read_bytes()))
    return exe, pins, dict(mapping=meta, compiler=compiler.splitlines(), flags=args, artifact=pins["binary"])


def vectors(profile):
    balance = 4 if profile == "research" else 7
    for status, cmd, bits in product(STATUS, COMMAND, product((False, True), repeat=6)):
        tenant, worker, epoch, time, authority, link = bits
        used = status not in ("available", "credited")
        a = dict(status=status, balance=balance-int(used), spent=int(used),
                 effects=int(status != "available"), audit=2 if status == "credited" else int(used))
        r = dict(command=cmd, scope=profile, tenant=profile if tenant else "outside",
                 worker="worker" if worker else "unknown", writer="worker",
                 epoch=5 if epoch else 4, current=5, tick=9 if time else 10, expiry=10,
                 authorized=authority, correlated=link, cost=1)
        yield dict(account=a, request=r)
    for cost in (0, balance, balance+1, 65535):
        yield dict(account=dict(status="available", balance=balance, spent=0, effects=0, audit=0),
                   request=dict(r, command="commit", cost=cost))


def reference(a, r):
    """An independent accounting table. Authorization and scheduling precede accounting."""
    correct = (r["scope"], r["worker"], r["epoch"]) == (r["tenant"], r["writer"], r["current"])
    if not correct or not r["authorized"] or r["tick"] >= r["expiry"]:
        return a
    changes = {("available", "commit"): "uncertain", ("uncertain", "confirm"): "received",
               ("uncertain", "reject"): "absent", ("absent", "compensate"): "credited"}
    target = changes.get((a["status"], r["command"]))
    if target is None or (target != "uncertain" and not r["correlated"]):
        return a
    debit = r["cost"] if target == "uncertain" else 0
    if target == "uncertain" and not 0 < debit <= a["balance"]:
        return a
    delta = debit - (a["spent"] if target == "credited" else 0)
    return dict(status=target, balance=a["balance"]-delta, spent=a["spent"]+delta,
                effects=a["effects"]+int(debit != 0), audit=a["audit"]+int(target in ("uncertain", "credited")))


def execute(exe, rows):
    def wire(row):
        a, r = row["account"], row["request"]
        values = [STATUS.index(a["status"]), a["balance"], a["spent"], a["effects"], a["audit"],
                  r["command"], r["scope"], r["tenant"], r["worker"], r["writer"], r["epoch"],
                  r["current"], r["tick"], r["expiry"], int(r["authorized"]), int(r["correlated"]), r["cost"]]
        return " ".join(map(str, values)) + "\n"
    lines = run(exe, data="".join(map(wire, rows)).encode()).splitlines()
    results = []
    for line in lines:
        code, balance, spent, effects, audit = map(int, line.split())
        require(0 <= code < len(STATUS), "unknown result")
        results.append(dict(status=STATUS[code], balance=balance, spent=spent, effects=effects, audit=audit))
    require(len(lines) == len(rows), "missing Rust output")
    return results


def measure(expected, observed):
    require(expected and set(observed) <= set(expected), "unknown case or empty denominator")
    ratings = ["missing" if k not in observed else "accepted" if fingerprint(expected[k]) ==
               fingerprint(observed[k]) else "rejected" for k in expected]
    bands = [ratings[i:i+128] for i in range(0, len(ratings), 128)]
    scores = lean(scores=bands)["scores"]
    totals = {name: sum(s[name] for s in scores) for name in ("passed", "rejected", "missing")}
    require(totals == dict(passed=ratings.count("accepted"), rejected=ratings.count("rejected"),
                           missing=ratings.count("missing")), "score disagreement")
    return dict(total=len(expected), **totals)


def compare(profile, exe):
    rows = list(vectors(profile))
    refs = [reference(q["account"], q["request"]) for q in rows]
    answers = []
    for pos in range(0, len(rows), 128):
        answers.extend(lean(cases=rows[pos:pos+128])["cases"])
    require(answers == refs, "Lean vs reference mismatch")
    actual = execute(exe, rows)
    expected = {fingerprint(q): a for q, a in zip(rows, refs, strict=True)}
    require(len(expected) == len(rows), "duplicate obligation")
    result = measure(expected, dict(zip(expected, actual, strict=True)))
    require(result["passed"] == len(rows), "Rust vs specification mismatch")
    changed = sum(q["account"] != a for q, a in zip(rows, refs))
    require(0 < changed < len(rows) and {a["status"] for q, a in zip(rows, refs)
            if a != q["account"]} == set(STATUS[1:]), "vacuous transition coverage")
    return dict(**result, changed=changed, unchanged=len(rows)-changed,
                definition=fingerprint([TRACE, expected]), trace=TRACE)
