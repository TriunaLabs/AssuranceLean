"""Read-only enterprise review. Nothing here can call an infrastructure provider."""
import json
from pathlib import Path
import subprocess

from securesystemslib.exceptions import VerificationError
from authority import ENGINE, serialized
from documents import fields, label, nat, sha
from evidence_wire import pairs, invalid
from guarded_review import signed
from records import digest, encode, require

PROJECT = Path(__file__).resolve().parents[1]
CHECK = ENGINE.with_name("enterprise_check" + ENGINE.suffix)
APPROVAL = "application/vnd.assurance.deployment-review.v1+json"
OBSERVATION = "application/vnd.assurance.provider-observation.v1+json"
# Keys are uses of evidence. Reuse a result exactly while every input to that use is unchanged.
USES = {
    "intent": ("design", "requirements", "writer"),
    "correspondence": ("rust", "manifest", "lock", "compiler", "features", "binary", "invariant",
                       "model", "checker", "gate"),
    "measurement": ("requirements", "tests", "evaluator", "invariant", "binary", "measurement"),
    "plan": ("design", "writer", "plan", "tree", "provider", "schema", "providerLock", "config"),
    "runtime": ("provider", "schema", "state", "observed", "writer", "config"),
}
USES["staging"] = tuple(sorted({k for inputs in USES.values() for k in inputs} | {"adapter", "guard", "ci"}))
LOCAL = {"rust": "rust/review-cell/src/main.rs", "manifest": "rust/review-cell/Cargo.toml",
         "lock": "rust/review-cell/Cargo.lock", "invariant": "AssuranceLib/Enterprise.lean",
         "model": "AssuranceLean/Rust.lean", "tests": "runtime/test_enterprise.py",
         "evaluator": "runtime/enterprise_benchmark.py", "adapter": "runtime/enterprise.py",
         "guard": "runtime/guarded_review.py", "gate": "EnterpriseGate.lean", "ci": "runtime/check_plan.py"}
MANDATORY = ("known", "leastPrivilege", "isolatedTenant", "inventory", "covered",
             "observed", "driftFree", "current", "measured")


def fingerprint(obj):
    return digest(encode(obj))


def local_inputs():
    return {**{k: digest((PROJECT / v).read_bytes()) for k, v in LOCAL.items()},
            "checker": digest(CHECK.read_bytes())}


def lean(*, cases=(), deployments=(), scores=(), uses=(), changed=()):
    query = dict(cases=cases, deployments=deployments, scores=scores, uses=uses, changed=changed)
    result = subprocess.run([str(CHECK)], input=encode(query) + b"\n",
                            capture_output=True, timeout=90, check=True)
    answer = json.loads(result.stdout)
    for key in ("cases", "deployments", "scores", "affected"):
        require(len(answer[key]) == len(query["uses" if key == "affected" else key]), "incomplete checker")
    return answer


def impact(before, after):
    fields(before, *USES["staging"])
    fields(after, *USES["staging"])
    changed = sorted(k for k in before if before[k] != after[k])
    computed = lean(uses=list(USES.values()), changed=changed)["affected"]
    # Full reference recomputes every use from its original inputs without the change set.
    full = [tuple(before[k] for k in keys) != tuple(after[k] for k in keys) for keys in USES.values()]
    require(computed == full, "dependency disagreement")
    return dict(changed=changed, affected=[k for k, v in zip(USES, computed) if v])


def flagged(value):
    if type(value) is dict:
        return any(map(flagged, value.values()))
    if type(value) is list:
        return any(map(flagged, value))
    require(type(value) is bool, "unsupported value mask")
    return value


def index(rows):
    require(type(rows) is list and 0 < len(rows) <= 256, "unsupported inventory")
    result = {}
    for row in rows:
        address = row["address"]
        label(address)
        require(address not in result, "duplicate address")
        result[address] = row
    return result


def inspect_plan(raw: bytes, design: dict):
    """Supported fragment of show -json. Opaque addresses, one root, exact provider schema."""
    require(0 < len(raw) <= 2_000_000, "plan size")
    p = json.loads(raw.decode("utf-8"), object_pairs_hook=pairs, parse_float=invalid, parse_constant=invalid)
    require(design["engine"] in ("terraform", "opentofu") and design["writers"] and
            design["resources"] and design["claim"], "unsupported design")
    require(p["format_version"] in ("1.0", "1.1", "1.2") and
            p["terraform_version"] == design["version"], "unsupported plan version")
    cfg = p["configuration"]
    root = cfg["root_module"]
    require(not root.get("module_calls") and not p.get("deferred_changes") and not p.get("errored")
            and p.get("complete", True) is True, "incomplete plan")
    resources, changes = index(root["resources"]), index(p["resource_changes"])
    require(set(resources) == set(changes), "unmapped resource")
    desired = design["resources"]
    graph, actions, planned = {}, {}, {}
    known = True
    for address, row in changes.items():
        c = resources[address]
        provider = cfg["provider_config"][c["provider_config_key"]]["full_name"]
        require(provider == row["provider_name"] == design["provider"] and
                row["mode"] == c["mode"] == "managed" and row["type"] == c["type"]
                and row["name"] == c["name"] and not c.get("provisioners")
                and not row.get("deposed") and not row.get("previous_address"),
                "unsupported provider, resource or provisioner")
        refs = list(c.get("depends_on", []))
        for expression in c.get("expressions", {}).values():
            require(set(expression) <= {"constant_value", "references"}, "unsupported expression")
            refs.extend(expression.get("references", []))
        require(all(x in resources and x != address for x in refs), "unmapped edge")
        graph[address] = sorted(set(refs))
        change = row["change"]
        actions[address] = change["actions"]
        require(actions[address] in (["no-op"], ["create"], ["update"]), "unsupported action")
        require("after_unknown" in change and type(change["after"]) is dict, "unknown change")
        require(actions[address] != ["no-op"] or change["before"] == change["after"],
                "inconsistent no-op")
        known = known and not flagged(change["after_unknown"])
        planned[address] = change["after"]
    require(type(p.get("resource_drift", [])) is list, "invalid drift report")
    return dict(plan=digest(raw), graph=graph, actions=actions, planned=planned, known=known,
                managed=set(planned) == set(desired) and graph == design["graph"],
                driftFree=not p.get("resource_drift"))


def assess(raw, design, captured, observed, approved, measurement):
    """The trusted importer supplies independently acquired state and actual build fingerprints."""
    plan = inspect_plan(raw, design)
    desired = design["resources"]
    actual = observed["resources"]
    fields(captured, *LOCAL, "checker", "config", "schema", "provider", "tree", "requirements",
           "providerLock", "compiler", "features", "binary")
    for key in ("passed", "missing", "rejected", "total"):
        nat(measurement[key])
    require(type(actual) is dict and type(observed["complete"]) is bool, "invalid inventory")
    fields(observed, "resources", "complete", "provider", "unmanaged", "state")
    require(type(observed["unmanaged"]) is list, "invalid drift report")
    pins = {**captured, "plan": plan["plan"], "observed": fingerprint(observed),
            "design": fingerprint(design), "state": observed["state"],
            "writer": fingerprint(design["writers"]), "measurement": fingerprint(measurement)}
    for value in pins.values():
        sha(value)
    delta = impact(approved, pins)
    rows = [*plan["planned"].values(), *actual.values()]
    checks = dict(
        known=plan["known"],
        leastPrivilege=all(r.get("rights") == ["stage-review"] and
                           r.get("security_group") == "private" for r in rows),
        isolatedTenant=all(r.get("tenant") == design["tenant"] for r in rows),
        inventory=plan["managed"] and set(actual) == set(desired) and
                  all(r.get("writers") == design["writers"] for r in rows),
        covered=observed["complete"] and observed["provider"] == design["provider"],
        observed=actual == plan["planned"] == desired,
        driftFree=plan["driftFree"] and not observed["unmanaged"],
        current=not delta["affected"], measured=measurement["passed"] == measurement["total"] > 0
        and measurement["rejected"] == measurement["missing"] == 0)
    eligible, = lean(deployments=[checks])["deployments"]
    require(eligible == all(checks.values()), "deployment disagreement")
    return dict(eligible=eligible, failed=[k for k in checks if not checks[k]],
                graph=plan["graph"], actions=plan["actions"], **delta)


def publish(operator, review, observation, raw_plan, captured, measurement):
    """Publish an assessment, never a grant. An authorized bad refresh must fence a previous pass."""
    operator._operator()
    require(operator.policy.enterprise, "enterprise review disabled")
    with serialized(operator.db):
        log = operator._load()
        now = operator.ledger.monitor._now()
        prior = log[-1]["head"] if log else operator.config
        # Service signs the exact previous cursor. Replayed observations cannot refresh their lease.
        obs = signed(observation, operator.roots, "service", OBSERVATION)
        require(obs["scope"] == operator.scope and obs["previous"] == prior, "STALE_SNAPSHOT")
        verdict = dict(eligible=False, failed=["unsupported"])
        expiry = now
        try:
            fields(obs, "schema", "scope", "previous", "tick", "expiry", "inventory")
            doc = signed(review, operator.roots, "authority", APPROVAL)
            fields(doc, "schema", "scope", "design", "approved", "expiry")
            require(doc["schema"] == "enterprise-review/1" and obs["schema"] == "provider-state/1"
                    and doc["scope"] == operator.scope and fingerprint(doc) == operator.policy.enterprise,
                    "SCOPE_MISMATCH")
            design = doc["design"]
            require(design["claim"] == operator.target and design["tenant"] == operator.scope and
                    design["writers"] == [operator.policy.worker], "wrong design")
            for tick in (obs["tick"], obs["expiry"], doc["expiry"]):
                nat(tick)
            expiry = min(obs["expiry"], doc["expiry"])
            require(obs["tick"] <= now < expiry and obs["expiry"]-obs["tick"] <= operator.policy.max_duration,
                    "expired observation")
            local = local_inputs()
            require(doc["approved"]["checker"] == local["checker"], "changed checker")
            verdict = assess(raw_plan, design, {**captured, **local}, obs["inventory"],
                             doc["approved"], measurement)
        except (KeyError, TypeError, ValueError, AttributeError, RecursionError,
                OSError, subprocess.SubprocessError, RuntimeError, VerificationError):
            pass
        # A continuous refresh of the same pinned basis preserves valid reservations.
        # Even a brief gap or a failed assessment advances the durable revision.
        invalidates = not verdict["eligible"] or not current(log, now)[0]
        operator._record(log, "deployment", expiry=expiry, verdict=verdict, invalidates=invalidates,
                         review=digest(review), observation=digest(observation),
                         plan=digest(raw_plan), inputs=fingerprint(captured),
                         local=fingerprint(local) if verdict["eligible"] else None)
        return verdict


def current(log, tick):
    event = next((e for e in reversed(log) if e["kind"] == "deployment"), None)
    if not event or not event["verdict"]["eligible"]:
        return False, None
    return tick < event["expiry"] and event["local"] == fingerprint(local_inputs()), event["expiry"]


def query(guard, cursor):
    """Read-only, authenticated impact view. No raw plan or observed secrets are projected."""
    with serialized(guard.db):
        log = guard._load()
        require(cursor.scope == guard.scope and cursor.incarnation == guard.policy.incarnation and
                cursor.sequence == len(log) and log and cursor.head == log[-1]["head"], "STALE_SNAPSHOT")
        e = next((row for row in reversed(log) if row["kind"] == "deployment"), None)
        require(e is not None, "missing deployment")
        return dict(current=current(log, guard.ledger.monitor._now())[0],
                    failed=e["verdict"]["failed"], affected=e["verdict"].get("affected", []))
