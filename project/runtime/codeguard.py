"""Bounded CodeGuard adapter. Trusted code reads objects in a host-owned Git mirror only."""
from dataclasses import dataclass
from collections.abc import Callable
import difflib
from itertools import product
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

from authority import ENGINE, file_hash, serialized
from documents import fields, label, nat, sha
from evidence_wire import integer, invalid, pairs, parse
from guarded_review import Guard, signed
from records import digest, encode, require

WORKER = Path(__file__).with_name("quality_worker.py")
CHECK = ENGINE.with_name("codeguard_check" + ENGINE.suffix)
EVENT = "application/vnd.assurance.code-event.v1+json"
REVIEW = "application/vnd.assurance.code-review.v1+json"
CHECKED = "application/vnd.assurance.code-check.v1+json"
STATUS = {"complete", "partial", "unavailable", "timeout", "skipped", "error"}
NATIVE = {"python-integrity", "node-syntax", "billing-replay"}
EXTERNAL = {"roslyn", "nuget", "semgrep", "snyk", "npm", "slop", "sarif"}
LIMIT = 262144
ARGS = ("authorized", "sameTenant", "current", "observed", "used")
VARIANTS = ("guarded", "omitAuthorization", "omitObservation")


def pin(obj):
    return digest(encode(obj))


def lean(reviews=(), attempts=(), variants=()):
    payload = encode(dict(reviews=reviews, attempts=attempts, variants=variants))
    data = subprocess.run([str(CHECK)], input=payload+b"\n", capture_output=True,
                          check=True, timeout=30).stdout
    result = json.loads(data)
    require(len(result["eligible"]) == len(reviews) and len(result["results"]) == len(variants),
            "missing verdict")
    return result


def git(repo, *args, data=None):
    # The host supplies the mirror and Git executable. Never initialize a candidate worktree.
    env = {k: os.environ[k] for k in ("PATH", "SystemRoot", "TEMP", "TMP") if k in os.environ}
    env.update(GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull, GIT_NO_REPLACE_OBJECTS="1",
               GIT_TERMINAL_PROMPT="0", GIT_OPTIONAL_LOCKS="0", GIT_NO_LAZY_FETCH="1")
    return subprocess.run(["git", "-C", str(repo), *args], input=data, capture_output=True,
                          env=env, timeout=15, check=True).stdout


def oid(value):
    require(type(value) is str and re.fullmatch(r"[a-f0-9]{40}|[a-f0-9]{64}", value), "bad revision")
    return value


def tree(repo, revision):
    raw = git(repo, "ls-tree", "-rlz", oid(revision))
    records = raw.rstrip(b"\0").split(b"\0")
    require(0 < len(records) <= 64, "unsupported tree size")
    files, size = {}, 0
    for entry in records:
        info, name = entry.split(b"\t", 1)
        path = name.decode("ascii")
        mode, kind, key, length = info.split()
        size += int(length)
        require(mode == b"100644" and kind == b"blob" and size <= LIMIT and int(length) <= 32768,
                "unsupported object")
        require(re.fullmatch(r"[a-zA-Z0-9._/-]{1,160}", path) and
                not set(path.split("/")) & {"", ".", ".."} and path not in files, "bad path")
        body = git(repo, "cat-file", "blob", oid(key.decode()))
        require(len(body) == int(length) and b"\0" not in body, "unsupported source")
        files[path] = body.decode("utf-8")
    return files


def capture(repo, event):
    base, head, merge = (oid(event[k]) for k in ("base", "head", "merge"))
    parents = git(repo, "rev-list", "--parents", "-n", "1", merge).decode().split()
    require(parents == [merge, base, head] and base != head, "wrong merge parents")
    before, after = tree(repo, base), tree(repo, merge)
    proposed = tree(repo, head)
    paths = sorted(set(before) | set(after) | set(proposed))
    rows = []
    for path in paths:
        values = [d.get(path) for d in (before, proposed, after)]
        dif = list(difflib.unified_diff((values[0] or "").splitlines(), (values[2] or "").splitlines()))
        hashes = [digest(v.encode()) if v is not None else None for v in values]
        rows.append(dict(path=path, base=hashes[0], head=hashes[1], merge=hashes[2], diff=pin(dif)))
    for row in rows:
        if not row["base"] and row["merge"]:
            row["renamedFrom"] = [r["path"] for r in rows if not r["merge"] and r["base"] == row["merge"]]
    return before, after, rows


def tools():
    node = shutil.which("node")
    return dict(scanner=file_hash(WORKER), host=file_hash(Path(__file__)), kernel=file_hash(CHECK),
                python=sys.version, node=file_hash(Path(node)) if node else "unavailable")


def mandatory(paths, extra):
    required = {"python-integrity", "billing-replay", *extra}
    for p in paths:
        if p.endswith(".js"):
            required.add("node-syntax")
        elif p.endswith((".cs", ".csproj", ".sln")):
            required.update(("roslyn", "nuget"))
        elif p.endswith(("package.json", "package-lock.json")):
            required.add("npm")
        elif not p.endswith((".py", ".md")):
            required.add("semgrep")
    return sorted(required)


def observation(tool, version, snapshot, run, status, raw, findings, *, grade="external",
                exit_code=None, database="none", config="default", rules="baseline"):
    require(tool in NATIVE | EXTERNAL and status in STATUS, "unknown analyzer")
    for key in (version, run, database, config, rules):
        label(key)
    sha(snapshot)
    return dict(schema="code-observation/1", tool=tool, version=version, database=database,
                config=config, rules=rules, snapshot=snapshot, run=run, grade=grade, status=status,
                exit=exit_code, report=digest(raw), findings=findings)


def sarif(raw, tool, snapshot, run, version, database):
    """Interchange is advisory. A SARIF file alone cannot establish invocation or coverage."""
    require(type(raw) is bytes and 0 < len(raw) <= LIMIT, "bad SARIF size")
    doc = json.loads(raw.decode("utf-8"), object_pairs_hook=pairs, parse_int=integer,
                     parse_float=invalid, parse_constant=invalid)
    require(tool in EXTERNAL and doc["version"] == "2.1.0" and len(doc["runs"]) == 1, "bad SARIF")
    block = doc["runs"][0]
    driver = block["tool"]["driver"]
    require(driver["name"].lower() == tool and driver["version"] == version, "wrong analyzer")
    require(type(block["results"]) is list and len(block["results"]) <= 80, "bad results")
    findings = []
    for result in block["results"]:
        label(result["ruleId"])
        location = result["locations"][0]["physicalLocation"]
        line, path = location["region"]["startLine"], location["artifactLocation"]["uri"]
        nat(line)
        require(line > 0 and re.fullmatch("[A-Za-z0-9._/-]+", path) and
                not path.startswith("/") and ".." not in path.split("/"), "bad location")
        findings.append(dict(rule=result["ruleId"], path=path, line=line))
    return observation(tool, version, snapshot, run, "partial", raw, findings, database=database)


def billing(variant):
    require(variant in VARIANTS, "unsupported implementation")
    inputs = [dict(zip(ARGS, bits)) for bits in product((False, True), repeat=5)]
    hypothesis = pin([variant, inputs, "debit-requires-all-controls/1"])
    result, = lean(attempts=inputs, variants=[variant])["results"]
    host, witnesses = [], []
    for row in inputs:
        controls = [row["authorized"], row["sameTenant"], row["current"], row["observed"], not row["used"]]
        needed = {"guarded": (0, 1, 2, 3, 4), "omitAuthorization": (1, 2, 3, 4),
                  "omitObservation": (0, 1, 2, 4)}[variant]
        charged = all(controls[k] for k in needed)
        host.append(charged)
        if charged and not all(controls):
            witnesses.append(row)
    require(result["debits"] == host and result["witness"] == next(iter(witnesses), None),
            "Lean and independent challenge disagree")
    return dict(hypothesis=hypothesis, variant=variant, cases=len(inputs), witness=result["witness"],
                host=pin(host), checker=file_hash(CHECK))


def scan(repo, event, profile):
    before, after, inventory = capture(repo, event)
    require(event["tools"] == tools(), "changed runner")
    required = mandatory([r["path"] for r in inventory], event["additional"])
    snapshot = pin([event, inventory, required])
    reports, symbols, challenge = [], {}, None
    with TemporaryDirectory() as work:
        env = {k: os.environ[k] for k in ("PATH", "SystemRoot", "TEMP", "TMP") if k in os.environ}
        worker = {}
        for name in required:
            raw, findings, code, status, version = b"", [], None, "unavailable", "unavailable"
            try:
                if name == "python-integrity":
                    version = sys.version.split()[0]
                    proc = subprocess.run([sys.executable, "-I", "-B", "-S", str(WORKER)], cwd=work,
                                          env=env, input=encode(dict(before=before, after=after)),
                                          capture_output=True, timeout=8)
                    raw, code = proc.stdout, proc.returncode
                    if not code:
                        worker = json.loads(raw)
                        findings, symbols = worker["findings"], worker["symbols"]
                        status = "complete"
                    else:
                        status = "error"
                elif name == "billing-replay":
                    continue  # Derived from the isolated parser output below.
                elif name == "node-syntax" and shutil.which("node"):
                    node = shutil.which("node")
                    version = subprocess.check_output([node, "--version"], env=env, cwd=work, timeout=5).decode().strip()
                    rows = []
                    for path, text in after.items():
                        if path.endswith(".js"):
                            proc = subprocess.run([node, "--check"], input=text.encode(), capture_output=True,
                                                  cwd=work, env=env, timeout=5)
                            rows.append([path, proc.returncode, digest(proc.stderr)])
                    raw = encode(rows)
                    code = max((abs(row[1]) for row in rows), default=1)
                    status = "complete" if not code else "error"
            except subprocess.TimeoutExpired:
                status = "timeout"
            except (OSError, ValueError, subprocess.SubprocessError):
                status = "error"
            reports.append(observation(name, version, snapshot, event["run"], status, raw, findings,
                                       grade="local" if name in NATIVE else "unavailable", exit_code=code,
                                       config=event["config"], rules=event["rules"]))
    python = next(x for x in reports if x["tool"] == "python-integrity")
    if python["status"] == "complete" and worker["variant"] in VARIANTS:
        challenge = billing(worker["variant"])
    reports.append(observation("billing-replay", "1", snapshot, event["run"],
                               "complete" if challenge else "partial", encode(challenge), [],
                               grade="local", exit_code=0 if challenge else None,
                               config=event["config"], rules=event["rules"]))
    require(event["tools"] == tools(), "changed runner")
    return dict(schema="code-evidence/1", profile=profile, snapshot=snapshot, event=event, files=inventory,
                symbols=symbols, required=required, reports=reports, challenge=challenge)

# Dependency edges are directed from prerequisite to dependent claim.
GRAPH = {"source": ["quality", "billing"], "tests": ["quality"], "requirements": ["quality", "billing"],
         "rules": ["quality"], "tools": ["quality", "billing"], "advisory": ["supply"],
         "config": ["supply", "quality"], "lock": ["supply"], "identity": ["billing"],
         "route": ["billing"], "observer": ["billing"], "proof": ["billing"],
         "quality": ["review"], "billing": ["review"], "supply": ["review"], "review": ["staging"]}


def impact(keys):
    known, order = set(keys), []
    require(known and known <= GRAPH.keys(), "unknown dependency")
    for key in GRAPH:
        if key in known:
            order.append(key)
            known.update(GRAPH[key])
    return order + (["staging"] if "staging" in known else [])


def changes(previous, current):
    """Compare captured candidate inputs, independently of the candidate's path list."""
    old, new = previous["event"], current["event"]
    require(old["scope"] == new["scope"], "cross-scope comparison")
    changed = set()
    for key, dependency in (("tools", "tools"), ("config", "config"), ("advisory", "advisory"),
                            ("rules", "rules"), ("dependencies", "proof"), ("author", "identity"),
                            ("policy", "requirements"), ("requirement", "requirements"),
                            ("test", "tests"), ("obligation", "tests"), ("additional", "tools")):
        if old[key] != new[key]:
            changed.add(dependency)
    a, b = ({r["path"]: r["merge"] for r in p["files"]} for p in (previous, current))
    for path in a.keys() | b.keys():
        if a.get(path) != b.get(path):
            if path in (old["test"], new["test"]) or path.startswith("tests/"):
                changed.add("tests")
            elif path.endswith((".lock", "lock.json")):
                changed.add("lock")
            else:
                changed.add("source")
    if previous["snapshot"] != current["snapshot"]:
        changed.add("review")
    ordered = impact(changed) if changed else []
    # Check the ordered walk against a reverse dependency search for each consumer.
    def depends(key):
        return key in changed or any(depends(k) for k, values in GRAPH.items() if key in values)
    require(set(ordered) == {k for k in [*GRAPH, "staging"] if depends(k)}, "impact disagreement")
    return ordered


def findings(packet):
    return [x for r in packet["reports"] for x in r["findings"]]


def verdict(packet, current, review, now):
    event, reports = packet["event"], packet["reports"]
    required = packet["required"]
    require(required and len(set(required)) == len(required) and
            len(reports) == len({r["tool"] for r in reports}) and
            {r["tool"] for r in reports} == set(required), "duplicate or missing report")
    evidence = []
    for r in reports:
        require(r["schema"] == "code-observation/1" and r["status"] in STATUS and
                r["run"] == event["run"] and r["snapshot"] == packet["snapshot"], "wrong run")
        sha(r["report"])
        qualified = (r["tool"] in NATIVE and r["grade"] == "local" and r["exit"] == 0
                     and r["rules"] == event["rules"] and r["config"] == event["config"])
        evidence.append(dict(tool=r["tool"], snapshot=r["snapshot"], status=r["status"],
                             qualified=qualified))
    fields(review, "schema", "evidence", "reviewer", "expiry", "dispositions")
    require(review["schema"] == "code-review/1" and review["evidence"] == pin(packet),
            "unbound review")
    label(review["reviewer"])
    nat(review["expiry"])
    issues = findings(packet)
    waivers = review["dispositions"]
    require(type(waivers) is dict and set(waivers) <= {pin(x) for x in issues}, "unknown finding")
    expiry = min(event["expiry"], review["expiry"])
    for waiver in waivers.values():
        fields(waiver, "reason", "expiry", "snapshot", "disposition")
        label(waiver["reason"])
        nat(waiver["expiry"])
        require(waiver["snapshot"] == packet["snapshot"] and waiver["disposition"] == "false-positive",
                "wrong disposition")
        expiry = min(expiry, waiver["expiry"])
    challenge = packet["challenge"]
    # The fixture proves only the declared debit and test, never arbitrary application code.
    closed = all(f["path"] in ("service.py", event["test"]) or f["path"].endswith(".md")
                 or f["base"] == f["head"] == f["merge"] for f in packet["files"])
    query = dict(expected=packet["snapshot"], candidate=pin([current, packet["files"], required]),
                 authentic=True, required=required, reports=evidence, now=now, expiry=expiry,
                 bound=closed and bool(challenge) and event["test"] in packet["symbols"] and
                 any(fn[0] == event["obligation"] for fn in packet["symbols"].get(event["test"], [])),
                 independent=review["reviewer"] != event["author"],
                 dispositions=all(pin(x) in waivers for x in issues),
                 critical=any(x["severity"] in ("critical", "high") for x in issues),
                 counterexample=bool(challenge and challenge["witness"]))
    ok, = lean(reviews=[query])["eligible"]
    checks = [(event == current, "STALE_SNAPSHOT"),
              (all(x["qualified"] and x["status"] == "complete" for x in evidence), "COVERAGE_UNKNOWN"),
              (now < expiry, "EXPIRED"), (query["bound"], "UNBOUND"),
              (query["independent"], "REVIEW_REQUIRED"), (not query["counterexample"], "COUNTEREXAMPLE"),
              (not query["critical"], "PROTECTED_OR_HIGH"), (query["dispositions"], "REVIEW_REQUIRED")]
    reason = next((why for passed, why in checks if not passed), "ELIGIBLE")
    require(ok == (reason == "ELIGIBLE"), "gate disagreement")
    return dict(eligible=ok, reason=reason, expiry=expiry)


@dataclass(frozen=True)
class Source:
    repo: Path
    # Protected CI context. Supplies the current event, independent of submitted evidence.
    latest: Callable[[], dict]
    policy: str


class CodeGuard(Guard):
    """AL-04 opt-in adapter. The only effect remains staging one local review packet."""
    def __init__(self, ledger, policy, roots, context, source: Source):
        super().__init__(ledger, policy, roots, context)
        self.source = source
        sha(source.policy)
        self.config = pin([self.config, "codeguard/1", source.policy])

    def _state(self, log):
        jobs, nonces, revision, running = super()._state(log)
        return jobs, nonces, revision + sum(e["kind"] in ("code-start", "code-change") for e in log), running

    def _current(self):
        event = self.source.latest()
        fields(event, "schema", "run", "scope", "base", "head", "merge", "expiry", "author",
               "policy", "additional", "tools", "rules", "config", "advisory", "requirement",
               "test", "obligation", "dependencies")
        require(event["schema"] == "code-event/1" and event["scope"] == self.scope and
                event["policy"] == self.source.policy and event["tools"] == tools(), "wrong runner or scope")
        for key in ("author", "run", "requirement", "test", "obligation"):
            label(event[key])
        require(event["requirement"] == self.target, "unbound requirement")
        for key in ("config", "rules", "advisory", "dependencies"):
            sha(event[key])
        require(type(event["additional"]) is list and set(event["additional"]) <= EXTERNAL, "unknown tool")
        nat(event["expiry"])
        for k in ("head", "base", "merge"):
            oid(event[k])
        tip = git(self.source.repo, "rev-parse", "--verify", "refs/heads/candidate").decode().strip()
        require(tip == event["merge"], "STALE_SNAPSHOT")
        return event

    def _deployment(self, log, due):
        ok, due = super()._deployment(log, due)
        e = next((x for x in reversed(log) if x["kind"] in ("code-start", "code-check", "code-change")), None)
        if not ok or not e or e["kind"] != "code-check" or not e["decision"]["eligible"]:
            return False, due
        decision = e["decision"]
        verify = signed(encode(e["signature"]), self.roots, "service", CHECKED)
        require(verify == decision, "wrong check signature")
        expiry = decision["expiry"]
        return (decision["event"] == pin(self._current()) and self.ledger.monitor._now() < expiry,
                expiry if due is None else min(due, expiry))

    def invalidate(self, changed):
        """An operator can withdraw eligibility, never grant it. Preserve the gap across restoration."""
        self._operator()
        affected = impact(changed)
        with serialized(self.db):
            log = self._load()
            self._record(log, "code-change", affected=affected)
        return affected

    def observe(self, raw_event):
        self._operator()
        event = signed(raw_event, self.roots, "ci", EVENT)
        require(event == self._current(), "STALE_SNAPSHOT")
        # Persist the fence and meter before starting a worker. Failure cannot restore an old check.
        with serialized(self.db):
            log = self._load()
            now = self.ledger.monitor._now()
            starts = [e for e in log if e["kind"] == "code-start"]
            require(self._state(log)[3] and now < event["expiry"] <= now+self.policy.max_duration, "STOPPED")
            require(all(e["run"] != event["run"] for e in starts), "CONFLICT")
            require(len(starts) < self.policy.requests and
                    sum(x["size"] for x in log if x["kind"] == "code-evidence") < self.policy.bytes,
                    "BUDGET_EXHAUSTED")
            self._record(log, "code-start", run=event["run"], event=pin(event))
        packet = scan(self.source.repo, event, self.ledger.policy.scope.profile)
        with serialized(self.db):
            log = self._load()
            require(log[-1]["kind"] == "code-start" and log[-1]["event"] == pin(event) and
                    self._state(log)[3] and event == self._current(), "STALE_SNAPSHOT")
            size = len(encode(packet))
            require(size <= 65536 and size + sum(x["size"] for x in log if x["kind"] == "code-evidence")
                    <= self.policy.bytes, "BUDGET_EXHAUSTED")
            self._record(log, "code-evidence", evidence=pin(packet), size=size, deadline=event["expiry"])
        return packet

    def decide(self, packet, raw_review, sign_check):
        self._operator()
        packet = parse(encode(packet))
        review = signed(raw_review, self.roots, "authority", REVIEW)
        with serialized(self.db):
            log = self._load()
            require(log[-1]["kind"] == "code-evidence" and log[-1]["evidence"] == pin(packet)
                    and self._state(log)[3], "STALE_SNAPSHOT")
            require(not set(self.policy.domains[0]) & set(self.policy.domains[2]), "shared review control")
            event = self._current()
            decision = verdict(packet, event, review, self.ledger.monitor._now())
            decision.update(schema="code-check/1", event=pin(packet["event"]), merge=packet["event"]["merge"],
                            scope=self.scope, evidence=pin(packet), review=digest(raw_review))
            signature = sign_check(parse(encode(decision)))
            require(signed(encode(signature), self.roots, "service", CHECKED) == decision and
                    event == self._current(), "STALE_SNAPSHOT")
            self._record(log, "code-check", decision=decision, signature=signature,
                         approval=parse(raw_review), deadline=decision["expiry"] if decision["eligible"] else None)
            return decision


def projection(packet, decision):
    """Read-only diagnostic export. Only paths, anchors and non-authoritative status leave the gate."""
    require(decision["evidence"] == pin(packet), "unbound decision")
    event = packet["event"]
    files = {r["path"]: r["merge"] for r in packet["files"] if r["merge"]}
    challenge = packet["challenge"]
    changed = {"tests" if row["path"] == event["test"] else "source"
               for row in packet["files"] if row["base"] != row["merge"]}
    return dict(schema="codeguard-view/1", profile=packet["profile"], requirement=event["requirement"],
                snapshot=packet["snapshot"], merge=event["merge"], files=files,
                findings=findings(packet), status=decision["reason"], authority=False,
                coverage={r["tool"]: r["status"] for r in packet["reports"]},
                dependencies=GRAPH, affected=impact(changed or ["review"]),
                route=["requester", "debit", "authorization", "tenant", "policy", "sink", "audit"],
                challenge="unavailable" if not challenge else
                ("witness" if challenge["witness"] else "no witness within 32 inputs"))
