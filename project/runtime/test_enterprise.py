"""AL-05 offline acceptance tests with two independently populated synthetic inventories."""
from copy import deepcopy
from dataclasses import replace
from itertools import product
from pathlib import Path
import json
import shutil
import sqlite3
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

from securesystemslib.signer import CryptoSigner
import enterprise as e
from enterprise import fingerprint as pin
import enterprise_benchmark as bench
from guarded_review import Policy
from records import encode, write
import test_guarded as staging
import test_selective as fixtures

PROVIDER = "registry.example/assurance/review"
BOUNDARY, INBOX = "review_boundary.private", "review_inbox.staging"
REPORT = {}


def design(tenant, target, profile):
    return dict(tenant=tenant, claim=target, provider=PROVIDER, writers=["worker"],
                engine="terraform" if profile == "research" else "opentofu", version="1.9.0",
                graph={BOUNDARY: [], INBOX: [BOUNDARY]},
                resources={k: dict(tenant=tenant, writers=["worker"], rights=["stage-review"],
                                   security_group="private") for k in (BOUNDARY, INBOX)})


def export(d):
    resources, changes = [], []
    for address, row in d["resources"].items():
        kind, name = address.split(".")
        item = dict(address=address, mode="managed", type=kind, name=name)
        resources.append(dict(**item, provider_config_key="review", depends_on=d["graph"][address]))
        changes.append(dict(**item, provider_name=PROVIDER, change=dict(
            actions=["no-op"], before=row, after=deepcopy(row), after_unknown={})))
    return dict(format_version="1.2", terraform_version=d["version"],
                configuration=dict(provider_config={"review": {"full_name": PROVIDER}},
                                   root_module=dict(resources=resources)), resource_changes=changes)


def inventory(db):
    # This reader has no plan parameter. It can independently witness out-of-band changes.
    rows = db.execute("SELECT address,tenant,writer,access,network FROM provider ORDER BY address").fetchall()
    return dict(provider=PROVIDER, state=pin(rows), complete=True, unmanaged=[],
                resources={address: dict(tenant=tenant, writers=[writer], rights=[access],
                                         security_group=network)
                           for address, tenant, writer, access, network in rows})


class Enterprise(unittest.TestCase):
    guard = staging.Staging.guard
    sign = staging.Staging.sign
    proposal = staging.Staging.proposal
    approve = staging.Staging.approve
    rows = staging.Staging.rows

    def setup_case(self, profile):
        f = fixtures.Selective.setup_case(self, profile)
        self.f = f
        self.keys = {k: CryptoSigner.generate_ed25519() for k in ("authority", "issuer", "service", "ci")}
        self.roots = {"keys": {r: dict(id=k.public_key.keyid, key=k.public_key.to_dict())
                               for r, k in self.keys.items()}}
        scope = f.ledger.scope
        self.provider = sqlite3.connect(":memory:")
        self.addCleanup(self.provider.close)
        self.provider.execute("CREATE TABLE provider(address PRIMARY KEY,tenant,writer,access,network)")
        for address in ("review_boundary.private", "review_inbox.staging"):
            self.provider.execute("INSERT INTO provider VALUES(?,?,?,?,?)",
                                  (address, scope, "worker", "stage-review", "private"))
        self.design = design(scope, f.target, profile)
        self.plan = export(self.design)
        actual = inventory(self.provider)
        self.metrics = MEASUREMENTS[profile]
        self.capture = dict(**BUILD, requirements=pin(bench.TRACE), tree=pin(self.plan["configuration"]),
                            provider=pin([PROVIDER, "1.0.0"]), schema=pin(sorted(actual["resources"][INBOX])),
                            providerLock=pin("fixture provider 1.0.0"), config=pin([profile, "local-only"]))
        self.original = dict(**self.capture, **e.local_inputs(), design=pin(self.design), plan=pin(self.plan),
                             observed=pin(actual), state=actual["state"], writer=pin(["worker"]),
                             measurement=pin(self.metrics))
        doc = dict(schema="enterprise-review/1", design=self.design, scope=scope,
                   approved=self.original, expiry=19)
        self.review = encode(self.sign(doc, "authority", e.APPROVAL))
        self.policy = Policy("enterprise-1", "worker", "operator", 2, 2048, 10,
                             (("a", "b"), ("c", "d"), ("e", "f")), True, True, True, pin(doc))
        self.worker, self.admin = self.guard(), self.guard("operator")
        self.admin.install()

    def observation(self, **changes):
        state = dict(inventory(self.provider), **changes)
        doc = dict(schema="provider-state/1", scope=self.admin.scope,
                   previous=self.admin.events()[1].head, tick=self.f.clock,
                   expiry=self.f.clock+5, inventory=state)
        return encode(self.sign(doc, "service", e.OBSERVATION))

    def refresh(self, **changes):
        return e.publish(self.admin, self.review, self.observation(**changes),
                         encode(self.plan), self.capture, self.metrics)

    def scenario(self, profile):
        self.setup_case(profile)
        self.assertFalse(self.worker.snapshot()["fresh"])
        original_obs = self.observation()
        baseline = self.refresh()
        self.assertTrue(baseline["eligible"])
        self.assertEqual(baseline["graph"][INBOX], [BOUNDARY])
        cursor = self.worker.events()[1]
        self.assertTrue(e.query(self.worker, cursor)["current"])
        with self.assertRaisesRegex(ValueError, "STALE_SNAPSHOT"):
            e.publish(self.admin, self.review, original_obs, encode(self.plan), self.capture, self.metrics)
        with self.assertRaisesRegex(ValueError, "SCOPE_MISMATCH"):
            e.publish(self.worker, self.review, self.observation(), encode(self.plan), self.capture, self.metrics)
        with self.assertRaisesRegex(ValueError, "configuration|POLICY_CHANGED"):
            self.guard(policy=replace(self.policy, enterprise="")).snapshot()
        first = self.proposal()
        self.assertEqual(self.worker.reserve(*first)["phase"], "reserved")
        same = self.worker.snapshot()["snapshot"]
        self.assertTrue(self.refresh()["eligible"])
        self.assertEqual(self.worker.snapshot()["snapshot"], same)
        self.assertTrue(self.worker.consume(*first[1:])["deliver"])
        with self.assertRaisesRegex(ValueError, "CONFLICT"):
            self.worker.consume(*first[1:])
        second = self.proposal("second", "n2")
        self.worker.reserve(*second)
        self.provider.execute("UPDATE provider SET network='public' WHERE address=?", (BOUNDARY,))
        drift = self.refresh()
        self.assertFalse(drift["eligible"])
        self.assertIn("leastPrivilege", drift["failed"])
        self.assertEqual(drift["affected"], ["runtime", "staging"])
        self.assertFalse(e.query(self.worker, self.worker.events()[1])["current"])
        with self.assertRaisesRegex(ValueError, "STALE_SNAPSHOT"):
            e.query(self.worker, cursor)
        self.provider.execute("UPDATE provider SET network='private'")
        self.assertTrue(self.refresh()["eligible"])
        outcome = self.worker.consume(*second[1:])["reason"]
        self.assertEqual(outcome, "STALE_SNAPSHOT")
        third = self.proposal("third", "n3")
        self.worker.reserve(*third)
        self.f.clock = 15
        self.assertEqual(self.worker.consume(*third[1:])["reason"], "STALE_SNAPSHOT")
        self.assertEqual(self.rows(), 1)
        self.assertFalse(self.refresh(complete=False)["eligible"])
        self.assertFalse(self.refresh(unmanaged=["unknown-writer"])["eligible"])
        self.assertTrue(self.refresh()["eligible"])
        self.plan["resource_changes"][0]["change"]["after_unknown"] = {"rules": [{"source": True}]}
        self.assertIn("known", self.refresh()["failed"])
        self.assertFalse(self.worker.snapshot()["fresh"])
        self.plan["configuration"]["root_module"]["resources"][0]["provisioners"] = ["unknown"]
        self.assertEqual(self.refresh()["failed"], ["unsupported"])
        REPORT[profile] = dict(claim=self.f.target, engine=self.design["engine"], baseline=baseline,
                               drift=drift, oldReservation=outcome, effects=self.rows(),
                               measurement=self.metrics, approved=self.original)

    def test_research(self):
        self.scenario("research")

    def test_prior_use(self):
        self.scenario("prior-use")

    def test_plan_controls(self):
        self.setup_case("research")
        for key, value, reason in (("tenant", "another", "isolatedTenant"),
                                   ("writers", ["worker", "other"], "inventory"),
                                   ("rights", ["admin"], "leastPrivilege")):
            self.plan = export(self.design)
            self.plan["resource_changes"][1]["change"]["actions"] = ["update"]
            self.plan["resource_changes"][1]["change"]["after"][key] = value
            self.assertIn(reason, self.refresh()["failed"])
        self.plan = export(self.design)
        self.plan["resource_drift"] = [{"address": INBOX}]
        self.assertIn("driftFree", self.refresh()["failed"])
        self.plan = export(self.design)
        self.plan["resource_changes"][0]["change"]["actions"] = ["delete"]
        self.assertFalse(self.refresh()["eligible"])
        self.plan = export(self.design)
        self.plan["resource_changes"].append(self.plan["resource_changes"][0])
        self.assertFalse(self.refresh()["eligible"])
        self.plan = export(self.design)
        self.plan["configuration"]["root_module"]["resources"][1]["depends_on"] = []
        self.assertIn("inventory", self.refresh()["failed"])
        self.plan = export(self.design)
        self.capture["compiler"] = pin("changed")
        self.assertEqual(self.refresh()["affected"], ["correspondence", "staging"])
        self.capture["compiler"] = BUILD["compiler"]
        self.metrics = dict(self.metrics, total=1, passed=1)
        self.assertEqual(self.refresh()["affected"], ["measurement", "staging"])
        self.assertEqual(self.rows(), 0)

    def test_read_only_gate(self):
        self.setup_case("prior-use")
        policy = dict(schema="plan-gate/1", roots=self.roots, scope=self.worker.scope,
                      previous=self.worker.config, maxDuration=10, approvedReview=self.policy.enterprise)
        bundle = dict(policy=policy, review=json.loads(self.review), observation=json.loads(self.observation()),
                      captured=self.capture, measurement=self.metrics)
        with TemporaryDirectory() as folder:
            plan, packet = Path(folder)/"plan.json", Path(folder)/"bundle.json"
            packet.write_bytes(encode(bundle))
            plan.write_bytes(encode(self.plan))
            cmd = [sys.executable, "-B", str(e.PROJECT/"runtime/check_plan.py"), str(plan), str(packet),
                   "--policy-digest", pin(policy), "--tick"]
            for tick, valid in [(10, True), (15, False), (10, False)]:
                result = subprocess.run([*cmd, str(tick)], capture_output=True, timeout=90)
                self.assertEqual(result.returncode, 0 if valid else 1, result.stderr)
                self.assertIs(json.loads(result.stdout)["eligible"], valid)
                self.assertNotIn(b"private", result.stdout)
                if tick == 15:
                    self.plan["resource_changes"][0]["change"]["after_unknown"] = True
                    plan.write_bytes(encode(self.plan))
        self.assertEqual(self.worker.events()[0], [])

    def test_external_metadata(self):
        self.setup_case("research")
        for checker in ("Verus", "Creusot"):
            obj = dict(schema="rust-proof-report/1", checker=checker, version="synthetic",
                       theorem="fixture", contract="AssuranceLib.Enterprise.step", assumptions=["fixture"],
                       symbol="review_cell::transition", source=self.original["rust"], binary=BUILD["binary"],
                       subset="safe-sequential-cell-u16-v1", result="checked", reportDigest=pin("fixture"))
            raw = encode(self.sign(obj, "ci", bench.PROOF_MEDIA))
            self.assertFalse(bench.external_report(raw, self.roots, pin(obj))["independentlyReplayed"])
            with self.assertRaisesRegex(ValueError, "unbound"):
                bench.external_report(raw, self.roots, pin(dict(obj, binary=pin("other"))))
        with TemporaryDirectory() as folder:
            clone = shutil.copytree(bench.CRATE, Path(folder)/"crate")
            (clone/"build.rs").write_text("fn main() {}", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "unreviewed"):
                bench.reviewed(clone, bench.read(bench.CRATE.parent/"reviewed.json"))
        self.assertFalse(self.worker.snapshot()["fresh"])

    def test_pins(self):
        self.setup_case("prior-use")
        for name in e.USES["staging"]:
            after = dict(self.original, **{name: pin("changed")})
            self.assertIn("staging", e.impact(self.original, after)["affected"])
        self.assertEqual(e.impact(self.original, self.original)["affected"], [])
        changed = dict(self.original, providerLock=pin("new"))
        self.assertEqual(e.impact(self.original, changed)["affected"], ["plan", "staging"])
        self.assertEqual(self.rows(), 0)

    def test_coverage(self):
        inputs = [dict(zip(e.MANDATORY, bits)) for bits in product((False, True), repeat=len(e.MANDATORY))]
        verdicts = e.lean(deployments=inputs)["deployments"]
        self.assertEqual(verdicts, [all(i.values()) for i in inputs])
        self.assertEqual(sum(verdicts), 1)
        expected = {"A": 1, "B": 2, "C": 3}
        self.assertEqual(bench.measure(expected, {"A": 1, "B": 9}),
                         dict(total=3, passed=1, missing=1, rejected=1))
        for wrong in ({}, {"A": 1, "D": 4}):
            with self.assertRaises(ValueError):
                bench.measure({} if not wrong else expected, wrong)


if __name__ == "__main__":
    fixtures.SOURCE = Path(sys.argv.pop(1))
    output = Path(sys.argv.pop(1))
    with TemporaryDirectory() as temp:
        executable, BUILD, info = bench.build(Path(temp))
        MEASUREMENTS = {profile: bench.compare(profile, executable) for profile in staging.PROFILES}
        for name, m in MEASUREMENTS.items():
            print(name, m["passed"], "Rust, Lean and independent reference comparisons", flush=True)
        if not unittest.main(exit=False, verbosity=2).result.wasSuccessful():
            raise SystemExit(1)
        write(output, dict(schema="enterprise-results/1", rust=info, profiles=REPORT))
