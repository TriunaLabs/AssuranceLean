# Continuous assurance gap assessment

## Baseline

Local main and origin/main matched at `a5c4bd169246967fb41f6f9850065bb21d058a8e` with a clean working tree before changes. The package is MIT licensed, version 0.16.0-alpha.1. The [Linux run](https://github.com/TriunaLabs/AssuranceLean/actions/runs/51445520051) reports Python 3.12.16, 21 passing native checks, 24 successful checks including the published calibration comparison. The Lean toolchain is pinned to 4.35.0. These results apply to that revision only.

The [frozen ledger](GAPS.md) maps 227 entries against this checkout. The 54 workstream and subsection entries, 57 reasoning entries, 18 acceptance controls, 94 appendix invariants and threat controls, one retry comparator and three external interfaces overlap. A row stays open when a test covers only part of the requested behavior.

| Baseline classification | Entries | Interpretation |
| --- | ---: | --- |
| existing-unverified | 59 | Related upstream behavior exists. Full acceptance remains unverified. |
| candidate | 129 | No corresponding implementation identified beyond the listed reuse point. |
| local-prototype-port-needed | 18 | The source reports work elsewhere. Its behavior requires upstream replay. |
| integration-blocked | 21 | The named integration needs a verified interface, authority or observation beyond this checkout. |

The scope of this inventory is tracked AssuranceLean source. No project-specific AGENTS file or canonical accepted LPC was found in this checkout. No project contract was found in the surrounding AssuranceLean directory either. Companion tool installations and contracts for other projects cannot establish an accepted revision. LPC conformance remains conversational (LPC-P). Owner acceptance, an independent human reviewer, external licenses and enforcement permissions are unresolved. No contract was created or migrated. The proposed order guides offline work only. No release, service activation or vendor certification follows from this audit.

## Reuse decision

The existing [ledger](project/runtime/revalidation.py) authenticates scoped revision pins, expands required parents and rejects hard cycles. [Lean](project/AssuranceLean/Revalidation.lean) evaluates nonempty conjunctions of alternative groups at a journal cutoff and effective tick. A challenge on any alternative vetoes its group. Mention edges stay outside the support relation. The [monitor](project/runtime/automatic_revalidation.py) already schedules starts and expiries and compares indexed recomputation against a full replay. The [knowledge registry](project/runtime/knowledge.py) records revocable applications separately from retained discoveries.

Keep those semantics and one journal. Extend the audited projection and test the existing writer boundary before considering a schema change. This leaves the evidence gate executable, historical batch format, signed packet schema and receipt commit interfaces unchanged. The new `rebound` key in `Ledger.changes` is additive. Strict response decoders must accept the additional field. The demonstration creates one table in an in-memory test database. Rollback of the projection requires no ledger migration.

| Route | Evidence available | Boundary still open |
| --- | --- | --- |
| Local evidence review | Signed fixture packets, gate results, writer transaction and historical replay | Host clock, reviewed mapping, SQLite writer and trusted roots remain premises. |
| Refund and payment | Modeled obligations and example adapters | The retry comparator needs its own exact mapping. No production payment path is certified. |
| Mock review | One local insert under a scoped grant | Issuer and caller identity are harness inputs. No remote effect or provider acknowledgement. |
| Context, egress, model assets, identity and external views | Related model and adapter tests only | External repositories, rights, bypass coverage and production enforcement were not assessed. |

## First increment

AL-00 and AL-15 gain an executable inventory check. CI validates the ID set, references, statuses and dependency names without the private specification. With the source available, the optional check also validates its digest and compares IDs parsed from headings and tables, expanding the compact external references. This checks traceability structure. It cannot establish semantic completeness or authorize a release.

AL-01.2, AL-03.2, K-02, K-07, AC-05, AC-07 and AL-GEN-040 gain partial coverage. Previously a still-ready result with a different support set was absent from the reopened and restored lists. A review commit already compared the full result. The new projection explains which supports changed. It also exposes intermediate changes through `Monitor.support_changes()` even when the final support matches the initial set. It reads and audits recorded batches without advancing the clock. Call the existing worker or `enable()` to process due boundaries.

| Effective tick | Synthetic research and prior commercial use |
| --- | --- |
| 12 | The primary observation and the backup support the same predicate. Preserve the original receipt. |
| 20 | The primary expires. Its dependent decisions reopen. The alternative stays ready on backup support. Reject the earlier mock grant and accept a freshly bound one once. |
| 21 | A challenge against the primary vetoes the alternative despite its backup. Block the mock operation. |
| 23 | The challenge expires. The alternative is ready again. A grant from before the challenge stays stale. |

The [Lean extension](project/AssuranceLean/AutomaticRevalidation.lean) proves backup survival for a challenge-free group with an expired first pin and satisfied remaining groups, challenge veto, exact modeled admission conditions and refusal after a support change. [Controls](project/Tests/RevalidationControls.lean) audit the axioms. [Independent fixture evaluation](project/runtime/test_support_changes.py) computes support directly from authenticated facts and recursive rules and compares every recorded readiness map and support transition. It shares inputs and authentication with the host. It is a separate algorithm written in the same change. No independent organizational sign-off or general model-to-code theorem is claimed.

The [mock sink](project/runtime/demo_support_changes.py) uses a conservative whole-scope generation. Any observed batch can invalidate a grant, including unrelated activity. A successful insert consumes its nonce. A duplicate has no further effect. Revalidation itself never invokes the sink. This exercise establishes neither commercial use nor scientific truth.

## Verification record

[Implementation 8ad5fd4](https://github.com/TriunaLabs/AssuranceLean/commit/8ad5fd4e2482ce253d4e07a715afea426cdc8fb0) passed the targeted Windows revalidation suite and the [Linux preview replay](https://github.com/TriunaLabs/AssuranceLean/actions/runs/52799216528). The Linux summary has 26 passing entries including two new baseline checks. It separately reports 21 native checks. The earlier count of 24 includes the calibration comparison.

Both hosts reported five batches per profile and exactly one mock insert per profile. The expiry reopened `scoped-analysis@1` and `conditional-statement-review@1` in research, and `historical-practice@1` and `counsel-packet-review@1` in prior use. Both retained `alternative@1` with changed support.

| Captured evidence | SHA-256 of original file |
| --- | --- |
| Windows local revalidation `validation.json` | `0ae0ffbf11dc1c256fd8e6b1da382a920b80e583cda4e1b76205997cf7a94957` |
| Linux preview artifact `summary.json` | `8449f76f41e1344b4944e61b12c7bae842a33031b124e3df0f7886c8fc2fdeea` |

These digests identify captured bytes. Reruns may produce different files. The first proof draft failed elaboration. The checked version supplies the remaining group premise and the contradiction from the veto explicitly.

## AL-01 follow-up

The [shared evidence exercises](project/ARGUMENTS.md) extend the same ledger to versioned arguments, scoped defeaters, separate review and action outcomes, bounded evidence decoding, quarantine and finite grounding. The frozen ledger describes the original checkout. The follow-up documents which obligations now have model proofs, which rely on executable checks and which remain open.

## AL-02 follow-up

[Native proof and countermodel verification](project/COUNTERMODELS.md) adds finite search, checked minimum witnesses, a symbolic bridge to the review predicate, compiled runtime comparison and compact dependency receipts. This covers the review fragment of AL-02.1–4 and provides evidence toward K-06, AC-03, AC-08 and AL-GEN-001–003. The baseline classifications remain historical.

## AL-03 follow-up

[Selective revalidation](project/SELECTIVE.md) extends the signed review examples with collection reads, changing dependencies, durable generation checks and restartable local replay. It adds scoped proof and test evidence for AL-03.1–3, K-04, K-05, AC-05 and AC-06. External observation and resource scheduling remain open.

## AL-04 follow-up

[Guarded runtime execution](project/GUARDED-EXECUTION.md) adds scoped evidence for AL-04.1–3 and AC-07. Both profiles exercise signed local staging, atomic request and byte accounting, independent receipt reconciliation and generation fences. Provider enforcement, automated disaster recovery and additional resource meters remain open.

## AL-05 follow-up

[Enterprise invariants, deployment drift and Rust](project/ENTERPRISE.md) covers AL-05.1–3 for the two scoped review workflows. Lean checks the accounting, authorization, deployment and correspondence models. The host compares an offline Rust binary with the model and exercises signed plan and observation checks. The provider fixtures are synthetic. Live provider coverage and distributed recovery remain open.

## AL-06 follow-up

[CodeGuard](project/CODEGUARD.md) provides scoped evidence for AL-06.1–3 and AC-11. The two profiles exercise signed Git scope, test integrity, synthetic billing challenges, dependency fences and diagnostic withdrawal. Original Slop and CodeGuard prototype integration, external scanner qualification and a protected production merge adapter remain open.

## AL-07 through AL-15 follow-up

The [paired replay](CONTROLS.md) extends the host and Lean controls through AL-15.
The [current audit](GAP-AUDIT.md) supersedes the original sequencing advice below.
The historical crosswalk stays unchanged. External provider enforcement, inherited experiment
parity, owner acceptance, current desktop integration and product qualification remain open.

## Reproduction and next controls

From the repository root with the [preview prerequisites](REPRODUCE.md), use fresh output directories.

```sh
git rev-parse HEAD
git status --short --branch
python -B project/check_baseline.py
python -B project/check_baseline.py --source PATH_TO_ORIGINAL_MARKDOWN
python -B project/validate_revalidation.py validation/support
python -B project/validate_preview.py validation/preview
```

The source comparison is optional. CI retains the check logs, native results and calibration comparison in the preview artifact. Review each run against its own commit.

1. Resolve the AL-00 accepted revision and owner decisions before changing protected intent. Maintain baseline classifications and record later evidence separately.
2. Continue AL-01 with immutable argument identities, typed defeaters, independent status axes, bounded decoding and collision quarantine. General disjunctions of complete derivations and grounded cyclic components remain open.
3. Add AL-02 proof preflight, independent bounded witnesses and exact dependency receipts. Then extend AL-03 to selector changes and proof of incremental agreement. Extend AL-04 to budgets, recovery and uncertain effects. Keep release evidence running throughout.
