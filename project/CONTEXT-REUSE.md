# When may a review reuse local context?

Consider a reviewer resuming a prior-use investigation. An observation now names a different
transaction. Even if the stored context lists the replacement exhibit's new digest, Lean reruns
the dossier check and rejects the mismatch. The same rule protects a study when an exhibit
comes from another cohort.

## Implemented under AL-07

[ContextReuse](AssuranceRuntime/ContextReuse.lean) extends the existing
[resume rules](AssuranceRuntime/ContextGuard.lean). The local [checker](ContextGate.lean) takes
pairs of a reuse request and a current review under `reuse-research` or `reuse-prior-use`.
It returns a Boolean per pair. A malformed pair fails individually. Eligibility requires all of
the following.

- The current [review](CORRESPONDENCE.md) passes, including the full evidence and correspondence checks.
- The original profile, scope and ordered list of exhibit roles and digests agree with that review.
  A change in order conservatively requires a fresh evaluation.
- The stored and live identities agree on tenant, purpose, policy, epoch, runtime, model, tokenizer,
  exact token prefix and manifest. The manifest matches the current continuation handshake.
- The handshake passes, the entry is unexpired, and the host reports guarded storage and an
  explicit reuse grant. A saving estimate cannot change the answer.

[Replay cases](../evidence/reuse.json) include one matching request per profile, each changed
exhibit pin, a wrong subject with matching pins, revoked permission, expiry, missing correction,
identity changes and malformed inputs. [The fixture](runtime/test_reuse.py) uses synthetic reviews.
[The proof audit](Tests/ContextControls.lean) checks the exact predicate, rejection on identity or
exhibit drift, and the requirement for a fresh passing review in each domain.

The host must authenticate the request, derive the manifest and mandatory fields from accepted
policy, bind digests to the real bytes and ordered token IDs, and supply trustworthy time,
permissions and epochs. Lean checks the supplied values. This experiment cannot release native
state, authorize a cold run, attest to the model or dispatch work.

## Live revalidation in the local broker

The [broker](runtime/context_broker.py) shares the continuation's SQLite transaction and
signed evidence ledger. Its worker needs a separate authority signature for each attempt.
The grant commits to the accepted session, profile, review, exhibit digests, selected sources,
runtime identity and exact token prefix. A current permission check can still veto the grant.

At each boundary the broker authenticates the journal and projects the source pins, event kinds
and validity windows to Lean. The `broker-research` and `broker-prior-use` queries check that
each role links to a live source, that the structured review passes and that the attempted
transition is legal. Challenges block support during their half-open intervals. Retirement
blocks it permanently from its effective tick. A pending evidence change fences use before
the monitor publishes its next decision. After a positive verdict the broker reads the
inputs again under the same write lock.

| Boundary | Passing path | If invalidated |
| --- | --- | --- |
| Build | Seal the synthetic token IDs in an ephemeral local vault | No entry retained |
| Restore | Decrypt locally and match the prefix | Discard the entry |
| Dispatch | Compute a pending local result digest | No work started |
| Finish | Match the pending digest and record it in the journal | Discard the pending result |

Lean proves that a blocked source makes the transition fail and that no sequence of later
operations can revive a quarantined attempt. The broker rejects replay of terminal operations.
The [signed replay](runtime/test_context_broker.py) interrupts four separate attempts at these
boundaries in each profile. The two profiles use different scoped connections to one database.

| Signed change | Decision after revalidation | Recovery |
| --- | --- | --- |
| Research mapping challenged for a cohort correction | The review reopens | After the challenge window ends, obtain a fresh signed continuation and grant |
| Observer withdraws an execution record through its remaining lifetime | The review still has a backup route, but the withdrawn pin fails | Select the backup explicitly and obtain fresh approval |

In both directions the unrelated profile finishes its existing work. The
[recorded results](../evidence/broker.json) also cover the source predicate separately with
unchanged review and permission inputs. Run `python -B validate_context.py OUT --source COUNTERMODELS`
from the project directory with a fresh output directory and the AL-02 replay as input.

This is local shadow execution. No model server runs. The worker returns only the phase,
reason and `action = hold`. The host vouches for the mapping between structured exhibits and
journal sources, runtime measurements, monotone epochs, permissions and the clock. A grant
binds that mapping. Lean checks its coverage and source status. Original `reuse/1` grants
remain bound to the whole signed scope. Checks occur at use boundaries.
There is no background cancellation of an external job or automatic cold execution.

## Selective invalidation and restart

An authority can approve `Broker.proposal(operation, expiry, recoverable=True)` under
`reuse/2` for a fresh local session. This explicitly authorizes recovery of the same
synthetic operation. Existing signatures cannot acquire that permission on restart.
The [route calculation](runtime/context_recovery.py) follows the selected argument,
its parent claims, required mappings, coverage, reviews and defeaters. It rejects
ambiguous choices and conditional arguments. The selected exhibit pins and the derived
premises are bound into the signed manifest. A backup needs its own approval.

| Change in one review scope | Direct attempt | Independently approved backup |
| --- | --- | --- |
| Research patient result corrected | Quarantine | Continue |
| Prior-use execution observation withdrawn | Quarantine | Continue |
| Independent reconciliation disputed during downtime | Continue | Quarantine even after the dispute expires |
| Shared mapping disputed | Both routes require the mapping and must stop | Stop |

The [recovery tests](runtime/test_context_recovery.py) run these cases for both profiles.
The interrupted reconciliation is deliberately absent from the exhibit list and required
by the backup argument. [Replay results](../evidence/recovery.json) include the matching
uninterrupted control and a worker whose runtime changed.

The worker first catches up the local evidence monitor. A pending publication defers use.
The current review reader must supply a fresh ledger head. The broker checks that the
signed evidence prefix is still present and that the accepted continuation, control revision,
epoch, identity, policy, exact exhibit bytes and runtime still match. Ordinary session grants
and unrelated effects keep their original freshness rules.

The [Lean proofs](AssuranceRuntime/ContextReuse.lean) characterize the required sources
and vetoes over the entire interval from grant to use. Appending notices about other pins
leaves a selected pin's continuity unchanged. Lean replays the committed commands and
checks that their resulting phase agrees with the journal. An interrupted dependency or
a phase mismatch forces quarantine. If the projection is intact and replay agrees, the
same boundary and review checks decide the next transition as in a running worker.

The journal records the operation and permit digests, command, phase and a commitment to
the deterministic pending result in one SQLite transaction. A new worker receives the signed
permit, public trust roots and fresh trusted inputs. It reconstructs the encrypted local
fixture only after the checks pass. Finishing recomputes the shadow result and compares the
commitment. A crash inside the transaction leaves the prior phase available for retry.
A committed terminal attempt is spent. No token IDs, vault keys or model state are persisted
by this checkpoint. The test interrupts a child process before commit and retries in a fresh
interpreter. It also retries after a committed finish.

The modeled guarantee assumes a faithful host projection of the signed evidence journal
and policy graph, trusted time and a durable local database. It does not cover rollback of
the entire database, arbitrary provider state, or exactly-once delivery to an external system.
Global control failures can still block every attempt.

## Next acceptance exercises

1. **Exercise competing workers.** Race two recovery workers on the same operation, including
   lost acknowledgments and a concurrent evidence change. Check for a single committed result
   and preserve independent permission for cold execution.
2. **Qualify a local provider in isolation.** Use an authorized disposable instance and a frozen
   task set. Record actual model and runtime identity. Compare paired runs with identical prompt
   tokens. Require a measured cold miss, a verified warm prefix hit, consistent counters,
   no truncation, matched outputs under a declared comparison rule and separately graded task
   correctness. Missing telemetry leaves qualification open. Keep native state local.
3. **Evaluate cost after correctness.** Predeclare workloads, drift, thresholds and holdouts.
   Compare recomputation, always using eligible storage, a fixed threshold and an adaptive
   suggestion under identical permissions. Include build, protection, restore, eviction,
   peak memory, tail latency and invalidation costs. Require a measured advantage over the
   strongest simple baseline before adopting an adaptive policy. Preserve safety vetoes
   independently of measured performance.

These exercises remain internal. Provider isolation, real cache behavior and performance
remain open in the [gap audit](../GAP-AUDIT.md).
