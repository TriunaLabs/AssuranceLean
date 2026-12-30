# AL-01 · Evidence for a review decision

A research reviewer has two ways to support a statement about a cohort. An observer can report a direct result, or a backup record can be reconciled independently. A prior commercial use reviewer has the same choice for an observation of execution at a particular site. Both require the full context. An unreconciled backup may describe a restricted subset. It cannot justify the full statement.

## Replay both cases

With the [preview prerequisites](../REPRODUCE.md), run from the repository root and choose a fresh output location.

```sh
python -B project/validate_revalidation.py validation/evidence
```

Read `validation/evidence-arguments.json` for the sequence of assessments. The native checks and automatic replay run alongside the older pin-policy exercises. For the new examples alone, run from `project` with the runtime dependencies installed.

```sh
lake build argument_review
python -B runtime/test_arguments.py ../validation/claims.json
```

The [fixture](runtime/test_arguments.py) builds and signs synthetic evidence locally. A separate recursive evaluator enumerates simple proof trees and checks Lean's routes, conditional routes, applicability and review readiness for every claim at each sampled snapshot. It shares the host's authenticated input. The monitor also reconstructs its batches with full evaluation to check the reverse index.

| Event | Research and prior commercial use |
| --- | --- |
| Missing coverage | Context cannot be established. |
| Backup with narrowing guard | A conditional route exists. Full review remains blocked. |
| Both routes complete | The conclusion is applicable. Review still needs its own evidence. |
| Review arrives | The review can be recorded. External action stays on hold. |
| Guard expires at 15 | A conditional explanation disappears. The full support set stays the same. |
| Direct observation expires at 20 | The independent route survives. The old receipt remains replayable and the old ticket cannot support a new commit. |
| Claim-wide adverse finding arrives | The target and two dependent decisions reopen even though an independent route still fits. |
| Finding expires at 25 | Review readiness returns. No action runs. |
| Review expires at 35 | The empirical argument remains applicable. Recording a new positive review is blocked. |
| Corrected observation supersedes the first | The new revision cannot substitute for a pinned input. |

## Data and decisions

The opt-in [ArgumentPolicy](runtime/arguments.py) shares the [Ledger](runtime/revalidation.py), [monitor](runtime/automatic_revalidation.py), signer roles, scoped pins and effective-time semantics. A separate native entry point preserves the executable hash of the original pin gate. Existing scopes retain their configured policy and engine. Start a fresh scope or database for a new manifest. There is no automatic conversion of old approvals.

* **AL-01.1** — Claims and argument revisions use scoped stable keys, positive revisions, exact predecessors, canonical content digests and distinct links for premises, required parents, narrowing guards, adverse evidence and mentions. The immutable manifest binds producer, recording tick, purpose, sensitivity, schema and encoder. The host supplies the reviewed mapping and configured observers. The ledger stores the manifest bytes and checks them on replay. Application IDs are unique within a manifest. A mention contributes no premise.
* **AL-01.2** — Each argument needs every premise and parent. Any complete unguarded argument suffices subject to mapping, coverage and vetoes. A challenged premise disables its own route. A live or disputed claim-level defeater blocks the entire claim. Parent applicability supplies a premise. A parent's review cannot replace a child's review. Assessments separate the formal implication, observed support, correspondence, coverage, applicability, activation, reviewer evidence and action. Work is idle after a synchronous evaluation. A review receipt can never dispatch an effect.
* **AL-01.3** — Use `Ledger.ingest(raw_bytes)` at the wire boundary. [Parsing](runtime/evidence_wire.py) requires canonical envelopes and payloads, a 64 KiB limit per object, depth at most 12, unique keys and unsigned integers below 2⁶³. Fractions and exponents are rejected in this schema. The existing signed role check and field validation follow. A pre-parsed dictionary cannot expose duplicate keys already discarded upstream. Multiplicity, clocks and identity are separate. Repeating an identical signed event returns its sequence. Authenticated identity or digest conflicts quarantine only the affected argument scope, storing the attempted digest, reason and journal position. The fence survives reopening the database. New evaluations and commits fail closed. Historical receipts can still be replayed under the original manifest. There is no automatic unquarantine.

## What Lean checks

[Arguments.lean](AssuranceLean/Arguments.lean) defines simultaneous rounds from the empty set. For each explanation it removes that conclusion while deriving its parents. A proof of finite support can never depend on that conclusion as its own seed. The finite graph size bounds the number of rounds. [ArgumentGate](ArgumentGate.lean) evaluates the same definitions. The [proof controls](Tests/RevalidationControls.lean) audit axioms and the validator runs Lean's kernel checker.

| Obligation | Lean declarations |
| --- | --- |
| Complete input conjunction, no vacuous or guarded release | `fires_iff` |
| Alternative arguments and independent controls | `supported_iff_route`, `alternative`, `review_needs_all` |
| Claim-level challenge precedence | `veto` |
| Every successful derivation has a finite proof tree | `finite_derivation`, `ready_grounded` |
| A component with no independent route cannot activate itself | `seedless` |

## Limits and next work

The formal result is a conditional theorem about the model. It does not establish a study result, a legal defense, authenticity of the underlying observation or authority to act. The host, immutable configuration, authenticated ingress, clock, SQLite writer and protected storage remain trust assumptions. Host parsing and quarantine have executable controls. They are outside the theorem. This implementation checks positive derivations and excludes unseeded cycles. A general completeness or incremental-equivalence theorem remains open.

This increment covers the evidence-review portion of AL-01. Further work includes cross-manifest migration and authorized quarantine resolution, observed versus recorded time provenance for all object families, exact decimal quantities, collection and negative-read dependencies, external ledger anchoring, and portable proof receipts binding imports, axioms and source to an independent checker. No contract revision, production integration or security profile changed.
