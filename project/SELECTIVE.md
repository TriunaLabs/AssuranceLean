# AL-03 · Continuous invalidation and selective replay

A previously unseen objection arrives after a review. At the next deadline the objection expires. A delayed worker sees the claim ready again. Can it safely reuse the old approval?

No. In the opt-in selective monitor each arrival and elapsed boundary has its own durable generation. The worker must publish the interrupted history in order, and a ticket issued before the interruption fails the current generation check. Previously committed receipts remain available for historical replay.

## Try the two signed examples

From the repository root with the [preview prerequisites](../REPRODUCE.md), choose fresh output directories.

```sh
python -B project/validate_countermodels.py validation/countermodels
python -B project/validate_selective.py validation/selective --source validation/countermodels
```

The first command produces the [AL-02 proof and correspondence evidence](COUNTERMODELS.md). The second checks the new Lean theorems and writes `timeline.json` and `validation.json`. The normal preview workflow runs these in sequence.

| Effective tick | What the replay checks |
| --- | --- |
| 10 | Establish a baseline for six claims. A late objection from a new source reopens the profile decision and its two dependents. A second arrival schedules a future restriction. |
| 14 | A use attempt observes the expiry before the timer runs. The transaction records the pending boundary and refuses the use. The worker restores readiness. |
| 20 | The direct observation expires. Independent confirmation still supports the claim. The three affected ready decisions record changed support. |
| 22 and 25 | A temporary extra parent makes the review depend on a cycle without independent support. After restart the worker visits both the interruption and the recovery. |
| 26 | A signed synthetic change notice names the protected review rule. Three proof roots and the countermodel and correspondence checks need fresh evidence. |
| 27 | A change with no registered mapping puts the full scope on hold. |

Research uses `conditional-statement-review@1`. Prior commercial use uses `counsel-packet-review@1`. Each has `packet@1` and `return@1` as downstream decisions. The decision and its two dependents reopen together. A citation alone does not propagate invalidation.

## How the pieces fit

* [SelectivePolicy](runtime/selective_policy.py) extends the existing versioned argument policy. A registered predicate watches a collection even when it is empty. A live member can veto a claim or add a required parent. Evidence remains scoped to the authenticated journal. For each change, breadth-first traversal uses both previous and current reverse edges and records a shortest path per trigger and affected decision.
* [SelectiveMonitor](runtime/selective_monitor.py) uses the same SQLite writer, evidence clock, native evaluator, immutable receipts and audit replay. The baseline is synchronous. Subsequent appends record pending work and a local outbox entry in the evidence transaction. A worker evaluates one generation outside the writer lock and checks the generation, prior published cursor, journal head, lease, effective boundaries, configuration and executable before publishing. A later arrival invalidates an in-flight attempt. It leaves every unprocessed generation queued.
* A new review requires a current generation. Pending work, a known due boundary and an unclassified change prevent current use. Historical evidence remains readable. The ordered queue limits failed or expired attempts per position to three. Exhaustion leaves the scope held. The outbox records local notifications only. Revalidation does not repeat an external effect.
* [ProofIndex](runtime/proof_impact.py) checks a trusted AL-02 receipt against the profile, policy, gate and source files. Signed declaration changes use the native proof references to mark affected roots. A change to `Assurance.ReviewLaw.required` reaches `original_exact`, `original_safe` and `nonvacuous`. Other roots keep their historical evidence. A changed source file without an approved declaration mapping blocks use conservatively. A notice cannot silently update a pinned proof or authorize a replacement.

## Verification boundaries

[Selective.lean](AssuranceLean/Selective.lean) proves preservation of unaffected grounding rounds, review readiness and direct supporting argument names. For fixed-size positive claim graphs, selective replay equals full recomputation given complete local change seeds, unchanged retained definitions and pin statuses, and a correct old cache. Both graph topologies contribute to the dependency closure. The proof permits cycles. The lease model separately proves rejection of stale or expired publications and one-position progress bounds. The [controls](Tests/SelectiveControls.lean) audit theorem axioms and check explicit stale-worker examples.

[Executable tests](runtime/test_selective.py) compare every generation with full native replay and a separate recursive evaluator. They cover two SQLite connections, a late worker, lost lease, retry exhaustion, missing timer delivery, a temporary topology change, altered inputs and outbox corruption. The two profiles each select 35 claim outputs across nine generations versus 54 for full replay. This counts selected claim outputs. Evaluation may still traverse prerequisites, and audit intentionally recomputes all claims. No wall-time improvement is inferred.

The producer, mapping, file system, local clock, journal writer, selector expansion and scheduling implementation remain host assumptions. File comparisons happen on monitored access and before publication. There is no guarantee about unobserved external changes. The scheduler identifies proof work and holds affected uses. A fresh verified manifest is required to replace changed proof bindings. Automatic proof repair, cross-workspace rollout, provider observation, global resource optimization and operational performance guarantees remain open. Existing synchronous policies and stored approvals are not migrated.
