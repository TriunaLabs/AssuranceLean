"""Reconcile the post-AL-15 evidence review with the frozen AL-00 register."""
from collections import Counter
from pathlib import Path
import sys
from check_baseline import ROOT, inventory

# Each entry names a bounded witness and what it still cannot establish.
AREAS = {
 "completeness":("project/AssuranceLean/Completeness.lean","Authenticate source exhibits and independent review"),
 "capsule":("project/runtime/curriculum_replay.py","Finite reuse only. Composition and independently measured transfer remain open"),
 "base":("BASELINE.md","Owner review and an accepted project contract"),
 "ledger":("project/runtime/test_arguments.py","General policies, migration and new authority roots"),
 "proof":("project/validate_countermodels.py","Additional theories, toolchains and production symbol mappings"),
 "watch":("project/runtime/test_selective.py","General selector completeness and distributed recovery"),
 "guard":("project/runtime/test_guarded.py","Enrolled external effect and independent observation"),
 "enterprise":("project/runtime/test_enterprise.py","Broader extraction and observed deployment correspondence"),
 "code":("project/runtime/test_codeguard.py","Protected hosted merge and measured provider coverage"),
 "session":("project/runtime/continuation.py","Live SHS, canonical contract acceptance and provider isolation"),
 "flow":("project/runtime/disclosure.py","Independent route coverage and real retention evidence"),
 "assets":("project/runtime/custody.py","Verified replica inventory and live destination enforcement"),
 "leases":("project/AssuranceRuntime/Custody.lean","Provider-specific rights, revocation and independent observations"),
 "probe":("project/runtime/inquiry.py","Longitudinal controls on independent worlds and sources"),
 "lesson":("project/AssuranceLean/Curriculum.lean","Larger catalogs and inherited experiment parity"),
 "inherit":("project/Tests/SemanticTransfer.lean","Receiving proof dependencies and withheld exercises"),
 "study":("project/runtime/profiles.py","Source mapping, wider estimators and independent replication"),
 "chart":("project/AssuranceLean/Profiles.lean","Reviewed mappings, custody attestation and human disposition"),
 "view":("project/studio.py","Current Studio and Unit integration, browser and accessibility checks"),
 "demo":("project/runtime/test_context.py","Independent workflow and virtual trace captures"),
 "measure":("project/validate_context.py","Resource, scale, recovery and workload qualification"),
 "research":("project/AssuranceLean/EvidenceProfiles.lean","Reviewed inputs, boundary evidence and real source correspondence"),
 "payment":("project/runtime/profiles.py","Only local intent staging. External authorization and settlement remain open"),
}
PHASES = "base ledger proof watch guard enterprise code session flow assets leases probe study view demo measure".split()
AC = "ledger ledger proof proof watch watch guard proof session probe code session flow assets leases chart view measure".split()
GROUPS = {"K-":"ledger ledger ledger watch watch proof guard ledger".split(),
          "CG-I":"session","SEA-":"flow","IG-":"leases","MG-":"assets","RS-":"study",
          "LG-":"chart","PA-":"chart","PU-":"chart","R-":"payment","QIE-":"probe"}

# Scope is specific to the stated claim in the register. No row authorizes release.
BOUNDED = set("""K-02 K-06 CG-I01 CG-I02 CG-I08 CG-I09 CG-I11
SEA-I01 SEA-I02 SEA-I05 SEA-I06 SEA-I07 SEA-I08 SEA-T01 SEA-T02 SEA-T04 SEA-T05 SEA-T07
MG-03 MG-07 IG-02 IG-04 IG-05 IG-11 IG-12 IG-13 IG-16
AL-GEN-001 AL-GEN-018 AL-GEN-028 AL-GEN-042 AL-GEN-052 AL-GEN-053
RS-01 RS-02 RS-06 LG-01 LG-02 PA-02 PU-01 PU-02 PU-03 R-17""".split())
OPEN = set("""CG-I07 CG-I12 SEA-I10 SEA-T08 SEA-T12 SEA-T13 SEA-T14 SEA-T15
MG-06 MG-09 MG-12 IG-07 IG-08 IG-14""".split())
BLOCKED = set("""AL-00 AL-06.2 AL-10.3 AL-13 AC-17 SEA-T06 MG-10 IG-10
QIE-GEN-033 QIE-GEN-034 QIE-GEN-035 AL-GEN-057""".split())
GEN_PART = {2,3,4,5,6,7,8,10,12,13,14,15,16,17,19,20,21,22,23,24,25,27,29,30,31,33,34,35,36,38,39,40,41,45,48,50,54,56}
NOTES = {
    "AL-GEN-002":"Run missing-tactic recovery and reschedule dependent jobs automatically",
    "AL-GEN-014":"Check model correspondence, novelty and empirical value for new targets",
    "AL-GEN-020":"Demonstrate evidence-gated method evolution on independent withheld domains",
    "AL-GEN-023":"Check new typed transforms and learner-authored schemas outside the fixed grammar",
    "RS-03":"Add per-thousand scaling and qualify display rounding",
    "RS-04":"Bind decimal scale to parsed source precision and estimator",
    "RS-06":"Equal typed calculations allow distinct replication records. Authenticate independent replication separately",
    "RS-05":"Exact cohort and run checked on the structured path. Verify real cohort membership at acquisition",
    "RS-07":"Six roles checked against the study target. Verify external citations and freshness at point of use",
    "PU-02":"Seven roles checked against one use target. Authenticate upstream exhibits and observer independence",
    "RS-08":"Expand exact observer trace to a full external premises ledger",
    "RS-09":"Full graph reachability and independent impact traversal",
    "AL-11.1":"Formal schemas and calibrated questions cover a finite Boolean family",
    "AL-11.2":"Recover inherited experiments and measure transfer across independent worlds",
    "AL-07.3":"Verify actual source provenance, dependency closure and sandbox enforcement",
    "AL-08.1":"Add multi-recipient linkage and rolling retention windows",
    "AL-09":"The graph assumes a complete enumerated set of access routes",
    "AL-11.3":"Replay teaching transfer with independent withheld scopes",
    "AL-12.1":"174 development targets replayed locally. External paper validation remains open",
    "AL-14.1":"Seven checks reach a staged inbox. Original workflow parity remains open",
    "AL-14.2":"Synthetic traces only. Obtain authorized matched avatar captures",
    "AC-01":"Cross-version schema migrations and identity reuse",
    "AC-02":"Expanded negative reads and alternative dependency topology",
    "AC-03":"Additional tactic, environment and mutation combinations",
    "AC-04":"More implementation mappings and changed deployment evidence",
    "AC-05":"Arbitrary topology changes beyond the finite selector corpus",
    "AC-06":"Multi-host workers, snapshot loss and lease partitions",
    "AC-07":"External idempotency and partial effect observation",
    "AC-08":"Broader typed fragments and resource exhaustion campaigns",
    "AC-09":"Independent mapping of untrusted native and tool outputs",
    "AC-10":"Reproduce inherited Genesis experiments with withheld domains",
    "AC-11":"Hosted branch protection and independent analyzer qualification",
    "AC-12":"Actual receiver and skill enforcement across provider boundaries",
    "AC-13":"Observe nonlocal acquisition, bypass and partial delivery",
    "AC-14":"Measure independent controls and coverage of real asset routes",
    "AC-15":"Observe native revocation and residual effective paths",
    "AC-16":"External source, trusted custody and interpretation review",
    "AC-17":"Obtain current four-mode host and run keyboard and mobile tests",
    "AC-18":"Measure tails, failures and recovery under representative concurrency",
}


def area(k):
    if k in {"RS-07","PU-02"}:
        return "completeness"
    if k=="AL-GEN-002":
        return "proof"
    if k in {"AL-GEN-013","AL-GEN-014","AL-GEN-016","AL-GEN-020","AL-GEN-023"}:
        return "capsule"
    if k in {"RS-01","RS-04","RS-06","RS-08","RS-09","LG-02","PU-01"}:
        return "research"
    if k in {"LG-01","LG-03","PU-03","AL-12.2"}:
        return "study"
    if k.startswith("IG-") and k not in {"IG-11","IG-12"}:
        return "assets"
    if k=="CG-I10":
        return "view"
    n = int(k[-2:]) if k[-2:].isdigit() else 0
    if k.startswith("AL-GEN"):
        if n in (10,11,13,16,17,24,27,32,43,50):
            return "inherit"
        if n in (28,42,48,52,53):
            return "lesson"
        return {3:"watch",12:"session",21:"watch",39:"ledger",40:"watch",41:"session"}.get(n,"probe")
    if k.startswith("AL-"):
        return {"AL-11.2":"lesson","AL-11.3":"inherit","AL-12.2":"chart"}.get(k,PHASES[int(k[3:5])])
    if k.startswith("AC-"):
        return AC[n-1]
    for prefix,v in GROUPS.items():
        if k.startswith(prefix):
            return v[n-1] if isinstance(v,list) else v
    raise ValueError(k)


def generate():
    ids = inventory()
    if not (BOUNDED|OPEN|BLOCKED|NOTES.keys()) <= ids or len(ids)!=227:
        raise ValueError("register drift")
    counts, seen, rows = Counter(),set(),[]
    for line in (ROOT / "GAPS.md").read_text(encoding="utf-8").splitlines():
        cells = [c.strip() for c in line.split("|")]
        if len(cells)<7 or cells[1] not in ids:
            continue
        key = cells[1]
        if key in seen:
            raise ValueError(key)
        seen.add(key)
        tag = area(key)
        path,gap = AREAS[tag]
        if not (ROOT / path).is_file():
            raise ValueError(path)
        state = "partial"
        if key in OPEN or key in {"AL-11.4","AL-11.5"} or (
                key.startswith("AL-GEN") and int(key[-2:]) not in GEN_PART):
            state = "open"
        if key in BOUNDED:
            state = "bounded"
        if key in BLOCKED:
            state = "blocked"
        counts[state]+=1
        if state=="open":
            gap = "No direct acceptance witness"
        if key.startswith("QIE-"):
            gap = "Draft schema only. No qualified external exchange"
        ref = "—" if state=="open" else f"[{tag}]({path})"
        rows.append(f"| {key} | {cells[2]} | {cells[6]} | {state} | {ref} | {NOTES.get(key,gap)} |")
    if seen!=ids:
        raise ValueError(seen^ids)
    totals = ", ".join(f"{counts[k]} {k}" for k in sorted(counts))
    return f"""# Gap audit after AL-15

The [original register](GAPS.md) retains its historical classifications. This review covers all 227 IDs,
including 57 Genesis entries and 18 acceptance controls. Parent milestones and subchecks overlap.
Counts measure register entries. They do not measure percentage complete.

**{totals}.** No release approval. The 18 acceptance controls still need broader evidence.

* **Bounded** covers the stated behavior in the finite or synthetic scope of the [walkthrough](CONTROLS.md).
* **Partial** identifies a relevant test or implementation with outstanding acceptance work.
* **Open** lacks a direct acceptance witness. The objective remains the work item.
* **Blocked** depends on external authority, unavailable host materials or independent evaluation. Links give local context.

For the new runtime paths see the [paired tests](project/runtime/test_context.py) and
[kernel audit](project/Tests/ContextControls.lean). The register checker verifies identities and links.
Classification is an engineering assessment, not an automated proof of satisfaction.

| ID | Priority | Control from baseline | Review | Local scope | Remaining boundary |
| --- | --- | --- | --- | --- | --- |
"""+"\n".join(rows)+"\n"


if __name__=="__main__":
    doc = generate().encode()
    target = ROOT / "GAP-AUDIT.md"
    if sys.argv[1:]==["--write"]:
        target.write_bytes(doc)
    if target.read_bytes()!=doc:
        raise SystemExit("stale gap audit")
    print(doc.decode().splitlines()[6])
