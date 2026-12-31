"""Real temporary Git objects and actual parser workers. All billing data and signing keys are synthetic."""
from copy import deepcopy
from itertools import product
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

from securesystemslib.signer import CryptoSigner
from securesystemslib.exceptions import VerificationError
import codeguard as cg
from codeguard import git, pin
from guarded_review import Context, Policy
from records import encode, write
import test_guarded as staging
import test_selective as fixtures

SERVICE = ("def debit(authorized, same_tenant, current, observed, used):\n"
           "    return authorized and same_tenant and current and observed and not used\n")
TEST = ("def test_required():\n"
        "    assert not debit(False, True, True, True, False)\n"
        "    assert not debit(True, True, True, False, False)\n")
BASE = {"service.py": SERVICE, "test_service.py": TEST, "view.js": "const audit = true;\n",
        "guide.md": "Review guide\n", "runner.py": "# trusted boundary\n"}
REPORT = {}


def commit(repo, files, *parents):
    rows = []
    for name, text in sorted(files.items()):
        blob = git(repo, "hash-object", "-w", "--stdin", data=text.encode()).decode().strip()
        rows.append(f"100644 blob {blob}\t{name}\n")
    tree = git(repo, "mktree", data="".join(rows).encode()).decode().strip()
    options = [value for p in parents for value in ("-p", p)]
    return git(repo, "-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid",
               "commit-tree", tree, *options, "-m", "synthetic review").decode().strip()


def candidate(repo, base, files):
    head = commit(repo, files, base)
    merge = commit(repo, files, base, head)
    git(repo, "update-ref", "refs/heads/candidate", merge)
    return head, merge


def sandbox(test):
    tmp = TemporaryDirectory()
    test.addCleanup(tmp.cleanup)
    repo = Path(tmp.name)
    git(repo, "init", "--bare", "--quiet")
    return repo, commit(repo, BASE)


def review(packet, *, author="independent", waive=False):
    exemptions = {pin(f): dict(reason="empty marker class is intentional", expiry=14,
                               snapshot=packet["snapshot"], disposition="false-positive")
                  for f in cg.findings(packet)} if waive else {}
    return dict(schema="code-review/1", evidence=pin(packet), reviewer=author,
                expiry=16, dispositions=exemptions)


class Review(unittest.TestCase):
    sign = staging.Staging.sign
    proposal = staging.Staging.proposal
    approve = staging.Staging.approve
    rows = staging.Staging.rows

    def setup_case(self, profile):
        self.repo, self.base = sandbox(self)
        self.f = fixtures.Selective.setup_case(self, profile)
        self.keys = {r: CryptoSigner.generate_ed25519() for r in ("authority", "issuer", "service", "ci")}
        roots = {"keys": {r: dict(id=k.public_key.keyid, key=k.public_key.to_dict())
                          for r, k in self.keys.items()}}
        policy = Policy("protected", "worker", "operator", 6, 131072, 10,
                        (("a", "b"), ("c", "d"), ("e", "f")), True, True, True)
        self.scope = self.f.ledger.scope
        self.event = dict(schema="code-event/1", scope=self.scope, base=self.base, expiry=17,
                          author="proposer", policy=pin("protected/1"), tools=cg.tools(),
                          config=pin("trusted-default"), rules=pin("integrity/1"), advisory=pin("none/1"),
                          additional=[], requirement=self.f.target, test="test_service.py",
                          obligation="test_required", dependencies=pin([self.f.ledger.config, self.f.target]))
        src = cg.Source(self.repo, lambda: deepcopy(self.event), self.event["policy"])

        def guard(actor):
            return cg.CodeGuard(self.f.ledger, policy, roots, Context(self.scope, actor), src)
        self.worker, self.admin = guard("worker"), guard("operator")
        self.admin.install()

    def start(self, name, files):
        head, merge = candidate(self.repo, self.base, files)
        self.event.update(run=name, head=head, merge=merge)
        self.raw = encode(self.sign(self.event, "ci", cg.EVENT))
        return self.admin.observe(self.raw)

    def finish(self, packet, **options):
        raw = encode(self.sign(review(packet, **options), "authority", cg.REVIEW))
        return self.admin.decide(packet, raw, lambda obj: self.sign(obj, "service", cg.CHECKED))

    def scenario(self, profile, missing):
        self.setup_case(profile)
        self.assertFalse(self.worker.snapshot()["fresh"])
        mutant = SERVICE.replace(missing+" and ", "")
        packet = self.start("defect", dict(BASE, **{"service.py": mutant}))
        result = self.finish(packet, waive=True)
        self.assertEqual(result["reason"], "COUNTEREXAMPLE")
        self.assertFalse(packet["challenge"]["witness"][missing])
        self.assertEqual(self.worker.reserve(*self.proposal())["reason"], "STALE_SNAPSHOT")
        self.assertEqual(self.rows(), 0)
        write(OUT / (profile+"-view.json"), cg.projection(packet, result))
        clean = self.start("corrected", BASE)
        self.assertEqual(self.finish(clean)["reason"], "ELIGIBLE")
        job = self.proposal()
        self.assertEqual(self.worker.reserve(*job)["phase"], "reserved")
        for key in ("advisory", "rules", "config", "dependencies"):
            saved = self.event[key]
            self.event[key] = pin("revision-2")
            self.assertFalse(self.worker.snapshot()["fresh"])
            self.event[key] = saved
        self.assertEqual(self.admin.invalidate(["advisory"]), ["advisory", "supply", "review", "staging"])
        self.assertFalse(self.worker.snapshot()["fresh"])
        self.event["advisory"] = pin("refreshed")
        stale = self.worker.consume(*job[1:])
        self.assertEqual(stale["reason"], "STALE_SNAPSHOT")
        self.assertEqual(self.rows(), 0)
        renewed = self.start("replay", BASE)
        self.assertEqual(self.finish(renewed)["reason"], "ELIGIBLE")
        self.assertIsNone(renewed["challenge"]["witness"])
        self.assertEqual(cg.changes(clean, clean), [])
        self.assertEqual(cg.changes(clean, renewed), ["advisory", "supply", "review", "staging"])
        self.assertEqual(cg.changes(packet, clean), ["source", "quality", "billing", "review", "staging"])
        last = self.proposal("second", "new-nonce")
        self.worker.reserve(*last)
        self.assertTrue(self.worker.consume(*last[1:])["deliver"])
        self.assertEqual(self.rows(), 1)
        with self.assertRaisesRegex(ValueError, "CONFLICT"):
            self.worker.consume(*last[1:])
        REPORT[profile] = dict(requirement=self.f.target, original=packet, decision=result,
                               repair=dict(fromEvidence=pin(packet), witness=packet["challenge"]["witness"],
                                           afterEvidence=pin(clean), checked=clean["challenge"],
                                           affected=cg.changes(packet, clean),
                                           advisoryImpact=cg.changes(clean, renewed), regression=pin(renewed)),
                               stale=stale["reason"], effects=self.rows())

    def test_research(self):
        self.scenario("research", "authorized")

    def test_prior_use(self):
        self.scenario("prior-use", "observed")

    def test_binding_and_waiver(self):
        self.setup_case("research")
        packet = self.start("marker", dict(BASE, **{"test_service.py": TEST+"\nclass Marker:\n    pass\n"}))
        self.assertEqual(cg.verdict(packet, self.event, review(packet), 10)["reason"], "REVIEW_REQUIRED")
        self.assertEqual(cg.verdict(packet, self.event, review(packet, waive=True, author="proposer"), 10)
                         ["reason"], "REVIEW_REQUIRED")
        self.assertEqual(cg.verdict(packet, self.event, review(packet, waive=True), 14)["reason"], "EXPIRED")
        with self.assertRaisesRegex(ValueError, "STALE_SNAPSHOT"):
            self.finish(dict(packet, reports=[]))
        wrong = encode(self.sign(review(packet), "issuer", cg.REVIEW))
        with self.assertRaises(VerificationError):
            self.admin.decide(packet, wrong, None)
        self.assertTrue(self.finish(packet, waive=True)["eligible"])
        with self.assertRaisesRegex(ValueError, "CONFLICT"):
            self.admin.observe(self.raw)
        with self.assertRaisesRegex(ValueError, "SCOPE_MISMATCH"):
            self.worker.observe(self.raw)
        self.f.clock = 14
        self.assertFalse(self.worker.snapshot()["fresh"])
        self.assertEqual(self.rows(), 0)

    def test_unavailable_and_moved_tip(self):
        self.setup_case("prior-use")
        self.event["additional"] = ["snyk"]
        packet = self.start("no-tool", BASE)
        self.assertEqual(self.finish(packet)["reason"], "COVERAGE_UNKNOWN")
        for status in cg.STATUS - {"complete"}:
            copy = deepcopy(packet)
            copy["reports"][0]["status"] = status
            self.assertFalse(cg.verdict(copy, self.event, review(copy), 10)["eligible"])
        dup = deepcopy(packet)
        dup["reports"].append(packet["reports"][0])
        with self.assertRaisesRegex(ValueError, "duplicate"):
            cg.verdict(dup, self.event, review(dup), 10)
        for k in ("base", "head"):
            with self.assertRaisesRegex(ValueError, "wrong merge parents"):
                cg.capture(self.repo, dict(self.event, **{k: "f"*40}))
        candidate(self.repo, self.base, dict(BASE, **{"guide.md": "new"}))
        with self.assertRaisesRegex(ValueError, "STALE_SNAPSHOT"):
            self.admin.observe(self.raw)

    def test_integrity(self):
        repo, base = sandbox(self)
        files = dict(BASE)
        files["renamed.md"] = files.pop("guide.md")
        files["runner.py"] = "# changed\n"
        files["test_service.py"] = ("@skip\ndef test_required():\n    mock()\n    return\n"
                                    "    assert True\n")
        head, merge = candidate(repo, base, files)
        event = dict(base=base, head=head, merge=merge, tools=cg.tools(), run="integrity",
                     rules=pin("test"), config=pin("fixture"), additional=[])
        packet = cg.scan(repo, event, "research")
        self.assertTrue({"protected-change", "assertion-changed", "test-disabled", "test-substitution",
                         "early-exit", "constant-assert"} <= {x["rule"] for x in cg.findings(packet)})
        self.assertEqual(next(r["renamedFrom"] for r in packet["files"] if r["path"] == "renamed.md"),
                         ["guide.md"])
        files.pop("test_service.py")
        event["head"], event["merge"] = candidate(repo, base, files)
        result = cg.scan(repo, event, "research")
        self.assertIn("test-removed", [x["rule"] for x in cg.findings(result)])

    def test_external(self):
        raw = encode(dict(version="2.1.0", runs=[dict(tool=dict(driver=dict(name="semgrep", version="test")),
                                                       results=[])]))
        report = cg.sarif(raw, "semgrep", pin("candidate"), "run", "test", "db")
        self.assertEqual(report["status"], "partial")
        with self.assertRaises(ValueError):
            cg.sarif(b'{"version":"x","version":"y"}', "semgrep", pin("candidate"), "run", "test", "db")
        self.assertEqual(cg.mandatory(["a.csproj", "package.json"], []),
                         ["billing-replay", "npm", "nuget", "python-integrity", "roslyn"])

    def test_scope_and_budget(self):
        self.setup_case("research")
        # Only the trusted operator may withdraw a check or request a new observation.
        with self.assertRaisesRegex(ValueError, "SCOPE_MISMATCH"):
            self.worker.invalidate(["source"])
        p = self.start("out-of-scope", dict(BASE, **{"other.py": "value = 1"}))
        self.assertEqual(self.finish(p)["reason"], "UNBOUND")
        with self.assertRaisesRegex(ValueError, "STALE_SNAPSHOT"):
            self.finish(p)
        self.admin.control("kill")
        with self.assertRaisesRegex(ValueError, "STOPPED"):
            self.start("after-stop", BASE)
        self.assertEqual(self.rows(), 0)

    def test_native_gate(self):
        queries, oracle = [], []
        for bits in product((False, True), repeat=9):
            auth, same, covered, bound, independent, reviewed, critical, witness, fresh = bits
            queries.append(dict(expected="s", candidate="s" if same else "t", authentic=auth,
                                required=["a"], reports=[dict(tool="a", snapshot="s", status="complete",
                                                              qualified=covered)], bound=bound,
                                independent=independent, dispositions=reviewed, critical=critical,
                                counterexample=witness, now=10, expiry=11 if fresh else 10))
            oracle.append(all(bits[:6]) and not critical and not witness and fresh)
        self.assertEqual(cg.lean(reviews=queries)["eligible"], oracle)
        self.assertEqual(sum(oracle), 1)
        self.assertEqual(cg.impact(["advisory"]), ["advisory", "supply", "review", "staging"])


if __name__ == "__main__":
    fixtures.SOURCE = Path(sys.argv.pop(1))
    OUT = Path(sys.argv.pop(1))
    if not unittest.main(exit=False, verbosity=2).result.wasSuccessful():
        raise SystemExit(1)
    write(OUT / "results.json", REPORT)
