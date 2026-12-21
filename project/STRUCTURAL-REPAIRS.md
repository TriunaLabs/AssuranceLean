# Deriving repairs from a failing transaction

AssuranceLean now reads a failing SQL statement, the table definitions, the host code that binds its parameters and the observed requirement failures. It proposes local edits, executes combinations in SQLite and asks Lean to check the minimum repairs. The [earlier four-choice benchmark](TRANSACTION-REPAIRS.md) still runs separately.

The research claim joins cohort 1 and count 12 on the same run. The prior commercial use claim joins operation 8 and an effect on build 42 in the same transaction. The separate searches gave the same results.

| Per profile | Result |
| --- | ---: |
| Defective source implementations | 13 |
| Edit subsets tried, including unchanged sources | 143 |
| Distinct statement pairs executed | 113 |
| Pairs rejected by a concrete counterexample | 94 |
| Pairs passing the complete workload | 19 |
| Minimum repairs across the 13 sources | 25 |

Different sources can reach identical SQL. The search charges one edit per added predicate, changed conflict action or restored update assignment. It counts tied edit sets separately and reuses the execution of each identical statement pair within a profile.

## A repair that looked right until Alice read again

The first two diagnostic schedules exposed every faulty source. They missed a defect in a newly generated repair.

In SQL 08 Alice had used revision 0 after the writer published revision 1. The generator proposed two guards. The schema showed that the current head and the reviewer's copy both reference the revision of the same evidence table. This suggested `c.current=k.revision`. The example also suggested a narrower guard, `c.current=0`, which accepts only the revision seen in the original copy.

Both guards passed schedules 7 and 678. The complete replay found **schedule 683**.

1. Bob reads revision 0.
2. The writer republishes the same observations at revision 1.
3. Alice reads revision 1.
4. Alice commits. The literal guard blocks her valid approval. The comparison between columns accepts it.
5. Bob attempts to commit with his stale copy.

The search kept 683 as a regression test for subsequent candidates. This schedule rejected ten distinct statement pairs per profile. Comparing the complete transition with the reference catches refusals of valid service as well as unsafe approvals.

## Four minimum repairs for an overwritten receipt

SQL 06 allowed Bob to replace Alice's receipt. The counterexample shows the phase before the attempted replacement. The SQL exposes an upsert, and the schema identifies the receipt's primary key. Each of these single edits passed every observed history.

| Derived edit | What supplied the idea |
| --- | --- |
| Change the conflict action to `DO NOTHING` | The insert updates a row on a key conflict. |
| Add `NOT EXISTS (SELECT 1 FROM tx_receipt r WHERE r.id=c.id)` | The projected ID is the receipt's primary key. |
| Add `c.phase='pending'` | The ticket began in the pending phase. |
| Add `c.phase<>'approved'` | The replacement happened while the ticket was approved. |

The absence check and the exclusion of the observed phase add two alternatives to the earlier search. Excluding one phase may be insufficient in a workflow with other transitions. The result here is limited to the tested protocol.

For a delayed reopening, the generator inspects the publication call. The host computes a new phase and passes it as parameter 2. The failing update uses only parameters 1 and 3. Adding `phase=?2` publishes the new phase with the revision.

## Minimum repairs for every source

**Receipt** below means any one of the four edits above. **Revision** compares the head with the copy. **Publication** restores the missing phase assignment.

| Source SQL | Required edits | Minimum cost | Tied solutions per source |
| --- | --- | ---: | ---: |
| 01, 03, 05 | Publication | 1 | 1 |
| 06 | Receipt | 1 | 4 |
| 07 | Receipt + Publication | 2 | 4 |
| 08, 10, 12 | Revision | 1 | 1 |
| 09, 11, 13 | Revision + Publication | 2 | 1 |
| 14 | Receipt + Revision | 2 | 4 |
| 15 | Receipt + Revision + Publication | 3 | 4 |

SQL 15 produced seven proposals. Lean checked all 64 subsets of size zero through three, including the 29 cheaper attempts. Four of the 35 three-edit combinations passed.

## What Lean verifies

The [generator](runtime/structural_repairs.py) supports the review store's insert-select with an upsert and its publication update. It reads SQLite metadata and the Python syntax tree. The [search](runtime/test_structural_repairs.py) receives the original failures and schedules and runs the proposed SQL in private databases. It uses no plan bits or catalog of passing destination IDs to construct edits.

The [Lean checker](Tests/StructuralRepairs.lean) verifies the original failure, step and operation that motivate each edit. It independently enumerates subsets through the claimed minimum, reconstructs their statement text and matches each pair to an execution record. Each rejection needs a connected trace with the claimed first nonconforming step. Each passing pair needs all 696 controlled histories and eight live races matching those histories. Lean checks all tied winners and excludes cheaper successes. The compiled proofs are rechecked by `leanchecker`.

Minimum means minimum **within the proposals generated for that source**. Parsing, candidate completeness, faithful SQLite execution and export remain host assumptions. This experiment does not prove correctness for arbitrary SQL or schedules. The underlying evidence is synthetic. No production repair is installed.

## Reproduce and inspect

From `project/` with the [pinned environment](RECEIPTS.md), use a fresh output path.

```sh
python -B validate_stategraph.py ../validation/structural-run
```

Open `structural/report.md` in that directory, or `stategraph/structural/report.md` in the GitHub replay artifact. The report lists the SQL fragments, witness steps and trial IDs. In `research.json` and `prior-use.json`, each case links edit indices to trials. Rejected trials include the trace. Passing trials link to their recovered database observations. Keep `StructuralReplay.lean` with the sibling `variants/VariantReplay.lean` and validation hashes.
