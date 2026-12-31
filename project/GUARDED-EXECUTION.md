# AL-04 · Guarded runtime execution

A review is ready. A worker reserves a place in the review inbox. A signed objection arrives before the worker uses the reservation. Can the worker still stage the packet?

**No.** The evidence generation has changed. The guard supersedes the reservation, preserves the nonce and releases the unused credits. Revalidation can change readiness, but cannot put a packet in the inbox.

## Follow the two examples

| Synthetic case | Authorized local destination | What remains on hold |
| --- | --- | --- |
| Research · `conditional-statement-review@1` | `research-review` | Publication and any claim about the underlying study |
| Prior commercial use · `counsel-packet-review@1` | `counsel-review` | External disclosure and any legal conclusion |

Both start with [the AL-02 proof receipt](COUNTERMODELS.md) and [the AL-03 evidence monitor](SELECTIVE.md). A packet contains a schema version, the review objective, its evidence head and `action=hold`. It contains no study records, transaction details, proof files or approval signatures.

1. Two roles sign the same canonical proposal. An authenticated worker previews and reserves task A. Preview changes nothing. Reservation claims one request and the exact number of packet bytes.
2. A fault between the inbox insert and the journal write rolls back both. A subsequent valid consume commits one row and its debit. When the response is lost, a restarted worker sees `dispatched` with receipt unknown. Replaying the grant, operation or nonce cannot produce a second row.
3. A separate observer signs the exact dispatch hash, scope, operation, payload digest and receipt outcome. The local decision stays historical. The recipient outcome becomes `observed` or `absent`. Neither result authorizes a retry or refunds the debit.
4. Task B reserves against the original inputs. Signed adverse evidence arrives. Dispatch returns `STALE_SNAPSHOT` even before the evidence worker runs. Revalidation finds the target unsupported. A fresh proposal returns `UNGROUNDED`. The inbox still contains exactly one packet.

The timeout test separately exercises a simulated recipient that commits or drops a packet before its response disappears. An independent query of the recipient store distinguishes the two outcomes. A late observation can arrive after a kill request. The concurrent test runs two SQLite connections against one remaining credit and races two attempts to consume the winner.

## Reproduce from the repository root

Use the [preview prerequisites](../REPRODUCE.md) and fresh output directories.

```sh
python -B project/validate_countermodels.py validation/countermodels
python -B project/validate_guarded.py validation/guarded --source validation/countermodels
python -B project/validate_guarded.py validation/replay --source validation/countermodels --replay validation/guarded/staging.jsonl
```

Each run creates disposable stores and signing keys. `staging.jsonl` records the ordered redacted scenarios. Replay regenerates the scenarios and compares every byte, including the profile, sequence, reason codes and effect count. The file cannot be submitted as a grant. `validation.json` records the toolchain, kernel checks and comparison counts. The normal preview compares against the [published transcript](../evidence/guarded-staging.jsonl) after selective replay.

## What Lean verifies

[GuardedReview.lean](AssuranceRuntime/GuardedReview.lean) defines the executable gate and its proofs. [GuardControls.lean](Tests/GuardControls.lean) audits axioms and checks positive and blocked histories for both profiles.

| Property | Scope |
| --- | --- |
| `exact_admission`, `dispatch_iff` | All mandatory checks pass on the current inputs and only a reserved operation may dispatch. |
| `no_charge`, `exact_debit` | Refusal consumes no credits. Delivery charges one request and the exact packet size within the available bounds. |
| `history_once`, `uncertain`, `no_retry` | At most one delivery per modeled operation over an arbitrary list of checks. Unmatched observations leave the phase unchanged. Reconciliation never enables another delivery. |
| `child`, `transitive` | Intersecting permissions and deadlines and taking the union of lineage preserves restrictions through ordinary derivations. |

[The independent interpreter](runtime/test_guarded.py) compares the compiled gate on all 256 Boolean combinations in each of six phases plus 24 time and budget boundaries per profile. The tests separately exercise signatures, binding substitutions, shared recovery domains, missing coverage, policy changes, stale incarnations, tampering, cursor gaps, deadline crossings, crash recovery, replay and races.

## Local API and trust boundary

[Guard](runtime/guarded_review.py) shares the serialized SQLite transaction helper with the existing authority. A trusted host supplies a scope-bound evidence ledger, policy, pinned roots, clock and authenticated actor context. The worker cannot choose a different recipient, purpose, action or payload shape. The operator controls the local queue. The issuer and authority must sign identical grants. Their control and recovery domains and the observer's domains must be disjoint.

- `snapshot()` reports current evidence. `snapshot(as_known=..., effective_at=...)` reconstructs a historical view. `explain` separates admission, expiry, current snapshot and recipient outcome.
- `events(cursor, limit)` emits a scope-specific sequence with a head digest. On a cursor mismatch, discard the projection and resnapshot. No projection grants permission.
- `preview` evaluates an isolated proposal without writing. `reserve` persists a held attempt or signed reservation. `consume` rechecks the grant, policy, current head, generation, incarnation, coverage, exact bytes and deadlines. An unavailable checker or invalid signature fails closed.
- `changes` checks a signed producer record and expected journal head under the evidence write lock. `revalidate` runs the evidence worker with a snapshot and idempotency key. A repeated result is historical.
- `control` records pause, resume or terminal kill separately from acknowledgment. A stop fences work immediately. Resuming requires acknowledgment of the pause and fresh grants. `expire` releases abandoned reservations while retaining their operation and nonce. `reconcile` records independent signed observations.

**Limits.** The verified transition model assumes accurate inputs and a persistent operation identity. The host authenticates records, computes available credits and supplies coverage and capability facts. Lean does not establish those facts, verify Python or SQLite, or prove completeness of the audit trail. A privileged direct write bypasses the guard, as exercised by a negative control. The log detects accidental edits against its retained head. It has no external rollback anchor. Restore requires a fresh trusted incarnation. A copied store stays fenced pending independent reconciliation and reprovisioning. There is no automatic restore or declassification path.

The only managed effect is the local SQLite inbox insert. No external service is contacted. A real provider would need its own atomic enforcement, independently authenticated observations, durable cross-store recovery and any additional resource meters. Local cancellation cannot retract an in-flight request. This is scoped evidence for AL-04 and AC-07.
