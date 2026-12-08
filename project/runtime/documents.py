"""Authenticate and type-check the records used by the live authority gate."""
import re
from records import digest, encode, require, verified_with_signer

POLICY = "assurance-runtime/1"
HEAD = "application/vnd.assurance.authority-head.v1+json"
GRANT = "application/vnd.assurance.grant.v1+json"
REQUEST = "application/vnd.assurance.request.v1+json"
CI = "application/vnd.in-toto+json"
PREDICATE = "urn:assurancelean:release-tests:v1"
EFFECTS = {"charge", "audit", "rollout"}


def fields(obj, *names):
    require(isinstance(obj, dict) and set(obj) == set(names), "unexpected document fields")


def label(value):
    require(type(value) is str and 0 < len(value) <= 256, "expected nonempty identifier")


def sha(value):
    require(type(value) is str and re.fullmatch("[a-f0-9]{64}", value), "invalid SHA-256")


def validate_roots(roots):
    fields(roots, "keys")
    fields(roots["keys"], "authority", "issuer", "service", "ci")
    ids, public_keys = set(), set()
    for role in roots["keys"].values():
        fields(role, "id", "key")
        sha(role["id"])
        key = role["key"]
        fields(key, "keytype", "scheme", "keyval")
        fields(key["keyval"], "public")
        public = key["keyval"]["public"]
        require(key["keytype"] == key["scheme"] == "ed25519" and isinstance(public, str)
                and re.fullmatch("[a-f0-9]{64}", public), "expected Ed25519 public key")
        require(role["id"] not in ids and public not in public_keys, "roles must have distinct keys")
        ids.add(role["id"])
        public_keys.add(public)


def nat(value):
    require(type(value) is int and 0 <= value < 2**63, "expected nonnegative time or revision")


def interval(obj):
    fields(obj, "start", "expiry")
    nat(obj["start"])
    nat(obj["expiry"])
    require(obj["start"] < obj["expiry"], "empty validity interval")


def scope(obj):
    fields(obj, "tenant", "artifact", "state", "policy")
    for k in ("tenant", "state", "policy"):
        label(obj[k])
    sha(obj["artifact"])


def target(obj):
    fields(obj, "scope", "subject", "worker", "environment")
    scope(obj["scope"])
    for k in ("subject", "worker", "environment"):
        label(obj[k])


def signed(env, roots, role, media):
    body, signer = verified_with_signer(env, roots, role, media)
    return dict(body=body, signer=signer, hash=digest(encode(env)))


def request(env, roots):
    doc = signed(env, roots, "service", REQUEST)
    r = doc["body"]
    fields(r, "id", "target", "operation", "grant", "ci", "authorized", "encrypted")
    target(r["target"])
    for k in ("id", "grant", "ci"):
        label(r[k])
    require(r["operation"] in ("payment", "deployment"), "unknown operation")
    require(type(r["authorized"]) is bool and type(r["encrypted"]) is bool, "invalid payment flags")
    return doc


def head(env, roots):
    d = signed(env, roots, "authority", HEAD)
    h = d["body"]
    fields(h, "tenant", "policy", "state", "revision", "previous", "window", "revoked", "grants", "evidence")
    for k in ("tenant", "policy", "state"):
        label(h[k])
    nat(h["revision"])
    require(h["revision"] >= 1, "invalid revision")
    if h["previous"] is not None:
        sha(h["previous"])
    interval(h["window"])
    require(isinstance(h["revoked"], list) and all(isinstance(x,str) and
            re.fullmatch(r"(key|doc):[0-9a-f]{64}",x) for x in h["revoked"]), "invalid revocation list")
    require(len(set(h["revoked"])) == len(h["revoked"]), "duplicate revocation")
    for bucket, role, media in (("grants","issuer",GRANT), ("evidence","ci",CI)):
        require(isinstance(h[bucket], dict), "invalid evidence directory")
        for name, envelope in list(h[bucket].items()):
            label(name)
            item = signed(envelope, roots, role, media)
            body = item["body"]
            if bucket == "grants":
                fields(body, "id", "target", "window", "effects")
                target(body["target"])
                require(isinstance(body["effects"],list) and set(body["effects"]) <= EFFECTS, "unknown grant effect")
                require(body["id"] == name and body["target"]["scope"]["tenant"] == h["tenant"], "grant binding")
            else:
                fields(body, "_type", "subject", "predicateType", "predicate")
                require(body["_type"] == "https://in-toto.io/Statement/v1" and body["predicateType"] == PREDICATE,
                        "unexpected CI statement")
                pred = body["predicate"]
                fields(pred, "id", "scope", "window", "suite", "passed")
                scope(pred["scope"])
                require(pred["id"] == name and pred["scope"]["tenant"] == h["tenant"], "CI tenant or ID")
                require(len(body["subject"]) == 1 and body["subject"][0]["digest"] == {"sha256":pred["scope"]["artifact"]},
                        "CI subject mismatch")
                require(pred["suite"] == "release" and type(pred["passed"]) is bool, "invalid test predicate")
                item["body"] = body = pred
            interval(body["window"])
            h[bucket][name] = item
    return d

