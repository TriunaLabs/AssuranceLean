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

## Next acceptance exercises

1. **Connect the broker to live dependencies.** Derive keys from signed continuation records
   and the actual source graph. Bind owner, recipient, policy revision, model weights, adapter,
   template, quantization, cache format and position rules. Recheck at build, restore, dispatch
   and result acceptance. Change a research mapping or prior-use observation between each pair
   of stages. Quarantine stale results, deny rollback and preserve an unrelated review.
   Require independent permission for cold execution. Abstain if authority is unknown.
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
