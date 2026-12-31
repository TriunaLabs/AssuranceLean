"""Read-only CI assessment of a plan, protected review and independently signed observation."""
import argparse
from pathlib import Path

from documents import fields, nat, sha, validate_roots
from enterprise import APPROVAL, OBSERVATION, assess, fingerprint, local_inputs, signed
from evidence_wire import parse
from records import encode, require


def check(raw_plan, bundle, policy_digest, tick):
    """policy_digest and tick come from protected CI, never the candidate bundle."""
    nat(tick)
    sha(policy_digest)
    fields(bundle, "policy", "review", "observation", "captured", "measurement")
    policy = bundle["policy"]
    fields(policy, "schema", "roots", "approvedReview", "scope", "previous", "maxDuration")
    require(fingerprint(policy) == policy_digest and policy["schema"] == "plan-gate/1",
            "untrusted gate policy")
    validate_roots(policy["roots"])
    nat(policy["maxDuration"])
    doc = signed(encode(bundle["review"]), policy["roots"], "authority", APPROVAL)
    obs = signed(encode(bundle["observation"]), policy["roots"], "service", OBSERVATION)
    fields(doc, "schema", "scope", "design", "approved", "expiry")
    fields(obs, "schema", "scope", "previous", "tick", "expiry", "inventory")
    for value in (doc["expiry"], obs["tick"], obs["expiry"]):
        nat(value)
    require(doc["schema"] == "enterprise-review/1" and obs["schema"] == "provider-state/1"
            and fingerprint(doc) == policy["approvedReview"]
            and doc["scope"] == obs["scope"] == policy["scope"] == doc["design"]["tenant"]
            and obs["previous"] == policy["previous"]
            and obs["tick"] <= tick < min(obs["expiry"], doc["expiry"])
            and obs["expiry"]-obs["tick"] <= policy["maxDuration"], "stale review")
    local = local_inputs()
    require(local["checker"] == doc["approved"]["checker"], "untrusted checker")
    result = assess(raw_plan, doc["design"], {**bundle["captured"], **local},
                    obs["inventory"], doc["approved"], bundle["measurement"])
    return {key: result[key] for key in ("eligible", "failed", "affected")}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("plan", type=Path)
    parser.add_argument("bundle", type=Path)
    parser.add_argument("--policy-digest", required=True)
    parser.add_argument("--tick", required=True, type=int)
    args = parser.parse_args()
    try:
        with args.plan.open("rb") as plan, args.bundle.open("rb") as bundle:
            result = check(plan.read(2_000_001), parse(bundle.read(65537)), args.policy_digest, args.tick)
    except Exception:
        # Withhold raw diagnostics. Parser messages can include sensitive plan values.
        result = dict(eligible=False, failed=["unsupported-or-unverified"], affected=["staging"])
    print(encode(result).decode())
    raise SystemExit(0 if result["eligible"] else 1)


if __name__ == "__main__":
    main()
