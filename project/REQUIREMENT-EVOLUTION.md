# What breaks when a review can return to pending?

The [next study](REQUIREMENT-DISCOVERY.md) automatically generates inspection permissions and checks which ones invalidate these verified repairs.

A review can now return to pending after approval. The original receipt stays in force. A reviewer can inspect current evidence and obtain a fresh ticket, but cannot issue another receipt for the same episode.

The old contract let implementations rely on a shortcut. A pending review could never have a receipt. The new operation makes that combination reachable.

## The first disagreement

Research joins a cohort manifest with an independent count by run. Prior commercial use joins an operation with an observed build effect by transaction. The same counterexample occurs with both evidence pairs.

| Call | Required behavior | Defective behavior |
| --- | --- | --- |
| Alice reads | Issue a revision 0 ticket | Same |
| Alice commits | Record Alice's receipt at revision 0 | Same |
| Reconsider revision 0 | Return to pending at revision 1 and retain Alice's receipt | Same |
| Bob reads | Issue a revision 1 ticket | Same |
| Bob commits | Refuse and retain Alice's receipt | Approve and replace it with Bob's receipt |

Reconsideration requires a supported, approved review with a receipt and the expected revision. It advances the revision, clears all old tickets and preserves the evidence, clock and receipt. A stale request, missing support or a review outside the approved phase leaves the review state unchanged.

## Revalidation results

The search includes every distinct target from the [previous minimum repairs](UNIVERSAL-REPAIRS.md), including previously correct programs, unselected ties and the repaired ceiling control. Each target is checked once per domain.

| Domain | Verified under the old contract | Still correct | Now fail | Previously selected | Selected failures |
| --- | ---: | ---: | ---: | ---: | ---: |
| Research | 64 | 44 | 20 | 49 | 15 |
| Prior commercial use | 64 | 44 | 20 | 49 | 15 |

Among the original 19 correct SQL implementations, eight fail. Among the four original correct event policies, two fail. The larger table also includes the distinct programs produced by earlier repairs.

**Affected target IDs in each domain**

| Family | Previously selected targets | Additional unselected targets |
| --- | --- | --- |
| SQL | 6, 16, 17, 26, 52, 107, 121, 226, 266, 324, 427 | 220, 221, 265, 305, 306 |
| Event policy | 648, 658, 666, 676 | None |

Multiple source decisions can use the same program. The 15 affected selected targets account for 32 SQL source decisions and 12 event-policy source decisions per domain. Target IDs refer to the previous program catalog. Source IDs belong to their separate SQL or event-policy lists.

## Minimum repairs

Each failing program needs one edit. The 16 SQL failures each have two minimum repairs. Preserve the existing receipt on a uniqueness conflict (`DO NOTHING`), or require the absence of a receipt in the insert predicate (`NOT EXISTS`). The [selector](REPAIR-SELECTION.md) prefers preserving the receipt because it avoids an extra read dependency. The four event policies each need one veto when the receipt is already present. This gives **36 minimum edit sets per domain**.

The generated migration file gives exact replacement programs. The study keeps historical versions and certificates for replay. It does not rewrite deployed systems or external evidence.

## What Lean checks

- [The runtime search](runtime/test_requirement_evolution.py) explores short histories in breadth-first order on both stores. It replays candidate changes on synthetic databases without reading the previous stress flags. It also tests stale and repeated reconsideration, copy invalidation, withdrawal and recovery after reopening the database.
- [The evolved contract](Tests/RequirementEvolution.lean) reuses the old specification on ordinary calls. An induction argument allows pending reviews with a receipt and proves that every later commit preserves that receipt. Both relational updates and event-log projection must agree with the contract on every finite serialized history.
- [Revalidation](AssuranceLean/RequirementEvolution.lean) keeps the original proof and checks whether the program meets the new requirements unchanged. A nonzero repair cost requires a concrete failure. Lean checks coverage against the prior catalogs, all minimum repairs in the existing edit menu, and the selected replacement. An unsuccessful search alone cannot establish correctness.
- The report compares the actual failures with the earlier hypothetical stress warnings only after proof checking. The two sets agree in this benchmark.

The proof assumes atomic serialization, the modeled evidence checks and Boolean credential validity. Database internals, real-world evidence authenticity, legal conclusions and liveness remain outside its scope.

## Reproduce

From the project directory with the pinned toolchain and runtime dependencies, choose an unused output directory.

```sh
python -B validate_stategraph.py ../validation/evolution-run
```

Open `requirement-evolution/report.md` for affected sources and targets. `migration.json` is keyed by domain and old target ID. Each entry gives the selected edits, replacement program, scores and tied options. The two domain files contain the executions, witnesses and tested candidates. `EvolutionReplay.lean` contains the checked classifications and `validation.json` binds the hashes. The GitHub artifact places them under `stategraph/requirement-evolution/`.
