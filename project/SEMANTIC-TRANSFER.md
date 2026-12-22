# Can an SQL finding predict a failure in an event log?

The [universal equivalence proof](UNIVERSAL-TRANSFER.md) extends these comparisons to arbitrary finite histories and shows where a probe-only match can fail.

A research reviewer read the current evidence after it was republished. SQL rejected the fresh ticket because the guard required `c.current=0`. The [event store](runtime/event_review.py) has no current-revision column. It reconstructs the revision by counting publication events. One generated policy vetoes every commit after the first publication (`later`). It makes the same mistake.

In [schedule 683](KNOWLEDGE.md), Bob reads revision 0, the writer republishes unchanged values, Alice reads revision 1, then Alice and Bob try to commit in turn. **Step 4** is the first divergence. Alice should succeed. Both implementations refuse her. Ten SQL variants per direction reproduce this failure.

The research example joins cohort 1 and count 12 by run. Prior commercial use joins operation 8 and an effect on build 42 by transaction. Only the roles of the expected and alternate values change. Event identity, time, reviewer, revisions, receipts, operations and phase must agree across both traces.

## Results per direction

| Source → destination | SQL trials | Rejected | Bounded passes | Distinct event policies |
| --- | ---: | ---: | ---: | ---: |
| Research SQL → prior-use event log | 113 | 94 | 19 | 34 |
| Prior-use SQL → research event log | 113 | 94 | 19 | 34 |

Each destination ran 30 distinct failing policies on the imported schedules. Those histories account for 64 source failures on schedule 7, 20 on 678 and 10 on 683. Each of the four remaining policies ran all 696 controlled schedules and eight live races. Multiple trials can share the same checked destination history. A bounded pass covers only the tested workload. Even the four passing policies disagree on some isolated inputs.

## How the transfer works

1. The [probe runner](runtime/semantic_review.py) executes each checked SQL pair against an isolated fixture. Six revision/ticket combinations, three phases and two receipt states yield 36 commit decisions. Six publication probes cover all phases with and without support. Some combinations deliberately lie outside normal workflows.
2. The host enumerates 64 event policies from five possible vetoes and immediate or deferred reopening. The 48 distinct decision tables are indexed under a versioned contract. For identical tables the first smallest veto set wins. Lookup uses the full table and scope before seeing destination results. An unknown table yields no match.
3. The original store updates relational tables. The destination appends one event per operation to a single SQLite log and projects state from the ordered history. Both use SQLite transactions and the same scheduler. Freshly recovered observations supply the destination evidence.
4. [SemanticTransfer](AssuranceLean/SemanticTransfer.lean) checks equal observations and findings across different key types, scoped to a workspace, contract and distinct profiles. [The benchmark](Tests/SemanticTransfer.lean) recomputes target decisions in Lean, checks the measured table against the target policy and checks that policy against the recovered commits and publications. Rejections require the same trace and first divergent step. Passing targets require complete model replay and exact live history matches. The source trial catalog has its own structural proof.

## Revalidation

Every use pins the probe contract, source catalog and destination stream adapter. Passing uses and traces involving same-value republication also pin the destination republication adapter. The registry holds applications pending until kernel replay succeeds.

| Tick | Dependency change | Suspended | Restored or activated | Eligible after proof |
| ---: | --- | ---: | ---: | ---: |
| 1 | All pins supported | 0 | 226 | 226 |
| 2 | Challenge prior-use republication | 49 | 0 | 177 |
| 3 | Challenge expires | 0 | 49 | 226 |
| 4 | Retire research stream adapter | 113 | 0 | 113 |

Lean checks the selective updates against full evaluation. The [restart test](runtime/test_semantic_transfer.py) also challenges a source catalog and advances the clock through expiry.

## Reproduce

From the project directory with the pinned toolchain and runtime dependencies, choose an unused output directory.

```sh
python -B validate_stategraph.py ../validation/semantic-run
```

Open `semantic/report.md` or the GitHub replay artifact at `stategraph/semantic/report.md`. The manifest links SQL trials to target policies and raw histories. The directory includes `SemanticReplay.lean`, the SQLite registry and validation hashes.

SQL execution, trace collection and serialization remain external assumptions. The kernel checks the supplied observations within the declared contract. This experiment establishes neither universal program equivalence nor minimum edit costs for the event store. Findings describe synthetic review behavior. They confer no scientific approval or legal standing.
