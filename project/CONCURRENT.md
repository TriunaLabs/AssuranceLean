# What if evidence changes while two reviewers commit?

A reviewer reads a supported ticket. The evidence is withdrawn, the monitor reopens the review, and the source restores the original values. A final check of those values passes. The reviewer can still issue a receipt from the **old** review. Checking the evidence revision at the instant of the write prevents that mistake.

The [sequential study](STATEGRAPH.md) treats each operation as indivisible. This study exposes two boundaries inside that model. A reviewer reads before committing. The evidence writer publishes a change before a separate notification reaches the monitor. The search checks **every intermediate state**, including intervals of unsupported approval that disappear before the final observation.

## Which safety goal?

Lean searched all 16 subsets of four synchronization rules. The minimum depends on what the system promises.

| Goal | Minimum | Selected synchronization |
| --- | ---: | --- |
| Every visible approval has current evidence | 2 | Reopen atomically on evidence loss, plus either a revision check or a current support check at commit. |
| Current support, no stale receipt and at most one receipt per ticket | 3 | Reopen atomically on evidence loss, compare the revision at commit and consume the ticket exactly once. |

For the full contract the minimum is unique within the four-rule family. Each of the six schedules without an evidence change must still produce exactly one successful receipt. For the support-only contract they must produce an approval. This prevents a policy that blocks every commit from passing.

The rules describe guarantees at the point of publication. A revision check in a separate read before the write leaves another opportunity for the record to change. In a real store, revision comparison, ticket consumption and receipt creation must share an atomic commit. Evidence publication must also prevent an unsupported approval from remaining visible while an asynchronous notification is pending.

## Which schedules failed?

Both cases start with one pending ticket and two valid records at tick 16. Each reviewer attempts one read followed by one commit. A failed read or a rejected write is an observable attempt that issues no receipt. One writer runs one of seven programs. It can stay idle, publish one of five adverse changes followed by notification, or withdraw, notify and restore the second record under a new revision.

| Profile | Schedules | Any violation | Unsupported approval | Stale receipt | Duplicate receipt |
| --- | ---: | ---: | ---: | ---: | ---: |
| Research | 666 | 424 | 396 | 316 | 164 |
| Prior commercial use | 666 | 424 | 396 | 316 | 164 |

Categories overlap. The same 666 schedules apply to each profile because they share the protocol. Six schedules have no writer. Each two-operation writer admits 90 orderings, and the three-operation writer admits 210. The five adverse changes are correction of either record, moving the second record to another event, withdrawal and expiry at tick 20.

| Missing rule | Example discovered with the other three rules enabled |
| --- | --- |
| Atomic reopening | The research review approves a patient count of 12. Publication changes the population to the pooled cohort. The claim remains approved until notification. In prior use the corresponding correction changes operation 8 to operation 9. |
| Revision comparison | A reviewer reads before withdrawal. The original count or build observation returns after reopening. The old ticket then passes a value check despite two intervening revisions. |
| Single consumption | Both reviewers read before either commits. The evidence stays valid. Both issue a receipt for the same ticket. |

For research, the reference requires cohort 1 and count 12 on the same run. For prior commercial use, it requires operation 8 and the observed effect on build 42 in the same transaction. The cases use the [generated evidence checks](EVIDENCE-ADEQUACY.md) and an independent reference that joins the raw observations.

## What Lean checks

- The [interleaving engine](AssuranceLean/Concurrent.lean) proves that the schedules it generates are exactly the merges preserving each lane's program order. It can combine any finite list of lanes. It checks every prefix and rejects a proposed repair that silently drops an operation.
- The [concurrency study](Tests/ConcurrentAdequacy.lean) recomputes the failing count, both minimum searches and the omission witnesses by kernel reduction. The search considers the entire workload, including schedules that passed under the original policy.
- The theorem `ConcurrentReview.discovered_safe` uses induction on the actual transitions. For either profile the selected full policy preserves all three safety properties over **any finite legal history** in this model. The two-rule alternatives have bounded search results only. Progress is tested on the uncontested controls. The study makes no general fairness or termination claim.
- The [independent replay](concurrent_checks.py) assigns positions to reviewers and fills the remaining positions with writer operations. It compares the schedule set, each violation category by schedule, both minimum sets and the witness for each missing rule against the Lean output.

This is a model of one ticket, two reviewers, ordered revisions and indivisible synchronization operations. It assumes the record meanings and source identities, and has no database, network failures, weak memory or real concurrent threads. The schedules are synthetic counterexamples to an incomplete protocol. They are not incident rates or findings against the deployed behavior of any service.

The [transactional review store](TRANSACTIONAL-REVIEW.md) now runs the same schedules against SQLite, races real worker connections and checks the committed histories in Lean.

## Reproduce

From `project/`, use the pinned Lean and Python toolchains and a fresh output directory.

```sh
python -B validate_stategraph.py ../validation/concurrent-001
```

Open `concurrent.md` for the concrete schedules with the first violating step highlighted. The event `second` restores the second source. In `concurrent.json`, each zero-based index in a category refers to the corresponding schedule in `work`. The validator also produces the sequential report and a shared `validation.json` listing the kernel-checked modules.
