# Review a handoff after the evidence changes

[Gap audit](GAP-AUDIT.md) · [Baseline](BASELINE.md) · [Lean checks](project/Tests/ContextControls.lean) · [Host scenarios](project/runtime/test_context.py)

The research reviewer and the prior commercial use reviewer each start with a supported decision.
Both receive a signed handoff, test a stale approval, stage one redacted packet into a local SQLite inbox
and then receive a new objection. The original proof receipt survives. Current eligibility changes.

| Profile | Decision reopened | Also reopened | What remains undecided |
| --- | --- | --- | --- |
| Research | conditional-statement-review@1 | packet@1 and return@1 | Whether the underlying finding replicates |
| Prior commercial use | counsel-packet-review@1 | packet@1 and return@1 | Whether counsel considers the evidence sufficient |

## Reproduce the paired review

Follow [the existing toolchain setup](REPRODUCE.md). From project/ with the runtime dependencies installed,
use fresh output directories. The full preview runs these checks too.

```sh
python -B validate_countermodels.py ../validation/inputs
python -B validate_context.py ../validation/controls --source ../validation/inputs
python -B check_audit.py
```

Open **review.html** in the controls directory. Compare the two source decisions, open the proof detail
and follow the ordered events. A reserved job becomes superseded after withdrawal and replacement.
A fresh job reaches the local inbox once. A changed policy stops another reserved job.
The final pause request and its acknowledgment are distinct. The objection lives in the evidence ledger.
The replay compares snapshots on either side of it. The 14 events per profile are the separate guard journal.

**research.json** and **prior-use.json** contain replay details. **capsules.json** records scoped proof reuse.
**validation.json** names the kernel checks. **manifest.json** records fingerprints of the selected sources,
the executable, inputs and outputs. New ephemeral keys, platform builds and timing samples change byte digests.
Only synthetic fixtures belong in this directory. Use a new store for this opt-in session format.
Stop the session and replay from verified inputs for rollback. No existing store is migrated.

Add `import AssuranceLean.EvidenceProfiles` to a domain-specific Lean file to load the RS-01 trace.
The standard umbrella keeps its original requirement inventory.

The [evidence completeness walkthrough](project/COMPLETENESS.md) describes the six research
premises and seven prior-use facts that Lean requires. See **completeness.json** for individual
omissions, rejected shortcuts and positive controls from the compiled interface and host.
The [correspondence walkthrough](project/CORRESPONDENCE.md) shows why a complete packet can
still fail when its exhibits describe different events. See **correspondence.json** for the replay.

## What the checks cover

| Work | Checked behavior | Trust boundary |
| --- | --- | --- |
| AL-07 | [Continuation](project/runtime/continuation.py) folds labels through revision-pinned ancestors, requires the seven retained fields, verifies four separately signed statements and rechecks live state before consumption. The local encrypted fixture admits one append per parent. | Host supplies an accepted synthetic LPC projection, fresh monotonic epochs, capability coverage and separate fixture keys. No canonical LPC editing, native provider, general skill execution or live SHS compatibility claim. |
| AL-07 reuse | The [local broker](project/CONTEXT-REUSE.md) binds attempts to a reviewed evidence prefix. Lean checks source windows, selected dependencies and replayed commands. [Both profiles](evidence/broker.json) discard interrupted work and [recover unaffected work](evidence/recovery.json) under explicit recovery grants. | The host maps exhibits to source pins and projects the policy graph. Recovery assumes durable local storage, a trusted clock and deterministic shadow work. Provider qualification remains open. |
| AL-08 | [Disclosure](project/runtime/disclosure.py) gates local reads, charges outstanding reservations, blocks combining site with time across connections, rechecks the exact canonical payload and reconciles a local sink. | Fixed vocabulary and host-defined window. Unknown delivery remains charged. No external route interception or retention observation. |
| AL-09 | [Custody](project/runtime/custody.py) collapses overlapping recovery domains and reports single-domain raw routes. Test an unknown inventory, inference-only grant, changed replica and exhausted copy allowance. | Enumerated routes and trusted ownership information. The transfer sink stores a receipt only. |
| AL-10 | [Privilege](project/AssuranceRuntime/Custody.lean) counts each covered tick once across half-open leases. The host reports residual paths through nested roles and checks denies and sequential conflicts. | Four named providers use normalized synthetic pages only. No tenant reads, enforcement or live revocation measurements. |
| AL-11 | [Inquiry](project/runtime/inquiry.py) freezes prospective probes, rejects stale responses and restores alternatives after withdrawal. [Lean](project/AssuranceLean/Curriculum.lean) proves survivor composition, minimum sublist cardinality and separating-exam uniqueness. Python independently enumerates small catalogs. | Four synthetic Boolean models and three probes in the paired example. [Capsules](project/runtime/curriculum_replay.py) reuse a checked AL-02 result under a signed, bounded objective. No new derivation or general learning claim. |
| AL-12 | [Evidence profiles](project/AssuranceLean/EvidenceProfiles.lean) include an established three-way observer, exact requirement trace, reviewed-scale arithmetic, attribution exclusion and cutoff intervals. [Packets](project/runtime/profiles.py) preserve missing facts and objections. Two partial references cannot form one complete witness. | Source mapping, timestamps, fact admission, reviewed cutoff and claim construction are inputs. No scientific, clinical or legal determination. No external filing or training. |
| AL-13 | [Projection](project/studio.py) renders redacted journal events from the authenticated offline reader. It checks ordering, source, watermark and replay consistency. Bad streams show unknown coverage. | Local static inspection only. A checksum cannot authenticate an arbitrary uploaded journal. The available v2 design does not establish current v3/v4 host modes, desktop integration or accessible mobile behavior. |
| AL-14 | [Workflow](project/runtime/profiles.py) compares seven ternary checks across 2,187 cases per profile. One passes. Separate payment intents support exact retry, conflict and zero-amount rejection. Virtual samples check error, limits, latency and changed rig settings. | Synthetic workflow, approvals and traces. Staging is the only action. Original vendor and avatar implementations, money movement and physical safety are outside the demonstration. |
| AL-15 | [Runner](project/validate_context.py) rechecks the Lean modules, runs both profiles and records nearest-rank p50, p95 and p99 in nanoseconds over 20 observations per metric. | Small local workloads only. The p99 is the sample maximum. No production latency or capacity claim. |

The coverage checker rejects unapproved proof axioms. The standard Lean allowance follows AL-02.
Lean checks propositions about the declared models. SQLite, signature verification, authentic input observation,
the host readers, executable correspondence outside the tested inputs and the independence of real principals remain assumptions.
A stale snapshot blocks use. Repair the evidence and obtain fresh approval. Revalidation alone never sends a packet.

The performance loop adds twenty distinct signed objections at a fixed tick after the exported replay.
The fence measurement includes append and the first observed fence. Selective publication includes durable work.
The paired full measurement only evaluates the current graph. Readiness must agree at every step.
These operations have different costs. Snapshot timing includes live receipt and executable checks.
Missing scale, resource, error-rate and recovery evidence is tracked under AC-18.

## Private development benchmark

The local triuna-174-v1 replay checked all 72 manifest entries and 174 distinct work identities.
The [worker](project/numerical.py) receives only operations and operands on standard input.
The [evaluator](project/benchmark174.py) checks reverse order and aliases, freezes the candidate output
before comparing review targets, and refuses a changed worker or frozen output. This is process separation
on a trusted host. The published reference methods were available during development.
The answer key, source records and per-case outputs are excluded from this repository.

With the authorized package and SciPy 1.17.1, run from project/ with a private output path.

```sh
python benchmark174.py freeze PACKAGE/bench/input PRIVATE.json
python benchmark174.py FROZEN_SHA256 PACKAGE PRIVATE.json
```

* The first freeze (4dab10fbd4b78473066c6bc55c5e2073a93076951e3db27d1336925d3c7db1e2) disagreed on one replication pair.
  The parser omitted a sample-size annotation inside a chi-square test.
* After fixing that format, freeze cbb33a5b0e986f7b623261df75fe0dbbaaf85b22533adfdba53d23c54e8833be matched all 174 targets.
  There were 135 computations and 39 abstentions, comprising 37 insufficient inputs,
  one ambiguous case and one without comparable statistics. The worker SHA-256 was
  ad44751085d1004a4160792bb750e10abc6bdf8af9e9a43be52b6c130f3b6fb1.
* Rational and integer operations use exact comparisons where specified. Floating targets use
  relative tolerance 1e-8 and zero absolute tolerance. This is a local Python development replay.
  The public CI exercises synthetic controls. The 174 tasks are outside the Lean proof count.

## Handoff

Prioritize the remaining P0 acceptance boundaries in [the audit](GAP-AUDIT.md).
Reproduce the inherited Genesis experiments against independently withheld inputs and recover the current
Execution Studio contract before claiming integration. Keep pilot enrollment, user testing and release separate.
No external provider, real evidence export or project contract change was authorized by this exercise.
