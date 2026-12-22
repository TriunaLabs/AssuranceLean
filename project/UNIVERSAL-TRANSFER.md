# Can a longer history distinguish two review implementations?

The [requirement correctness study](REQUIREMENT-CORRECTNESS.md) determines which side meets the contract and which equivalent implementations share defects.

**Yes, even when all 42 probes agree.** The search added an upper bound to the SQL commit guard. The first bound that passed every earlier probe was `c.current<=2`. Replaying successively longer runs of unchanged publications exposed this difference in both directions.

| Call | Direct relational update | Append-only event log |
| --- | --- | --- |
| 1–3. Republish the same supported evidence three times | Advance to revision 3 | Advance to revision 3 |
| 4. Alice reads | Issue revision 3 | Issue revision 3 |
| 5. Alice commits her fresh ticket | **Refuse** | **Approve** |

The [runtime search](runtime/test_universal_transfer.py) executes the extra guard on SQLite and the uncapped policy on a separate event database. Lean checks the SQL text, agreement on the old probe table, the five replies and the resulting proof of inequivalence. The search increases the publication count in this family of traces. It makes no global shortest-witness claim.

## What held for the original transfers?

| Source → destination | SQL and policy pairs proved equivalent | Distinct target policies | Additional failing control |
| --- | ---: | ---: | ---: |
| Research SQL → prior-use stream | 113 | 34 | 1 |
| Prior-use SQL → research stream | 113 | 34 | 1 |

Both controls are new comparisons outside the [original transfer catalog](SEMANTIC-TRANSFER.md). **Equivalence preserves defects.** Each direction includes 94 trials with a known failure against the review requirements. The remaining 19 passed the earlier workload. The new theorem concerns agreement between the implementations. It does not upgrade a bounded safety finding to universal safety or authorize a decision.

## Why the proof covers arbitrary lengths

1. [The generator](universal_proofs.py) proposes a typed syntax tree for each SQL pair. Lean renders it back to both original statements and checks the corresponding event policy against the exact slot in the prior semantic replay. An unfamiliar SQL fragment stops generation.
2. A read issues a copy at the current revision. The [invariant](Tests/UniversalTransfer.lean) proves no stored ticket comes from the future. With a valid copy, the original guards distinguish exactly three revision cases. Both revisions are zero, both are equal and positive, or the ticket is older. All phases and both receipt states are checked for each case. Missing and invalid credentials are handled separately. A numeric ceiling requires a new argument and fails this certificate.
3. Research joins a cohort and count by run. Prior commercial use joins an operation and observed build effect by transaction. The correspondence maps the expected pair (1, 12) to (8, 42) and the alternate pair (2, 13) to (9, 41), and reverses the map for the other direction. Keys, missing records and time are preserved. Lean proves that support agrees for arbitrary records, including mismatched keys and expired evidence.
4. The direct model updates the head, copies and receipt. The event model appends a decision and folds the log. One step preserves the relation between these representations. [Induction](AssuranceLean/UniversalTransfer.lean) then proves equality for **every finite serialized history**, starting with an empty log and a pending review at revision zero. The observation includes the reply and the entire normalized state after each call. Histories may repeat reads, commits, publications, stale writer attempts and notifications in any order.

## Scope and reproduction

The theorem is about the Lean semantics of the supported SQL fragment and event interpreter. It assumes atomic serialization, natural-number revisions and clocks, per-review isolation, a shared token-validity result, and the examples' support interval [16, 20). Token bytes, database engine correctness, crash recovery, external evidence authenticity and liveness are outside this proof. Concurrent operations are covered through their serialized order. The original execution tests remain in the pipeline.

Run from the project directory with the pinned toolchain and runtime dependencies. Use a fresh output directory.

```sh
python -B validate_stategraph.py ../validation/universal-run
```

Open `universal/report.md`, `universal/witnesses.json`, `universal/UniversalReplay.lean` and `universal/validation.json`. On GitHub these are in the replay artifact under `stategraph/universal/`. The generated theorems `ToResearch.equivalent` and `ToPrioruse.equivalent` quantify over the linked catalogs. Each namespace also contains `binding`, `observed` and `differs`.
