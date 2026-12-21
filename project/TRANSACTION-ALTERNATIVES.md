# Which concurrent sequences expose faulty transactions?

**Two schedules exposed all 13 faulty implementations in each profile.** The search ran the unchanged [SQLite store](TRANSACTIONAL-REVIEW.md) and 15 generated alternatives. Two alternatives also matched the control on every observation. The most informative failure occurred when a writer republished identical values at a new revision.

Both reviewers start with one pending ticket. The research claim requires cohort 1 and count 12 on the same run. The prior commercial use example requires operation 8 and an observed effect on build 42 in the same transaction. These are synthetic records.

The same validator now [synthesizes minimum repairs](TRANSACTION-REPAIRS.md) for each faulty implementation and runs the resulting SQL in fresh databases. Open `repairs/report.md` for the failure witnesses, competing fixes and cheaper designs ruled out.

## The minimum regression suite

The search tested 696 schedules per design per profile, then selected the fewest schedules that exposed every implementation with at least one safety failure. Lean checked the pair and ruled out every single schedule in that workload. Other pairs may work. Schedule IDs start at zero and steps start at one.

### Schedule 7 catches two different defects

1. Alice reads the ticket.
2. Bob reads the same ticket.
3. Alice commits and receives a receipt.
4. Bob attempts to commit. **SQL 06, 07, 14 and 15 overwrite Alice's receipt** with Bob's. There is still only one row, so counting rows would miss this defect.
5. The writer corrects the cohort from 1 to 2 in research, or the operation from 8 to 9 in prior use. **SQL 01, 03, 05, 09, 11 and 13 first fail here** by leaving the unsupported claim approved.
6. The monitor receives notification. Reopening now can hide the interval of unsupported approval from an end-state check.

### Schedule 678 catches stale receipts

1. Alice reads revision 0.
2. Bob reads revision 0.
3. The writer publishes revision 1 with the same values and event IDs.
4. Alice attempts to commit. **SQL 08 through 15 accept her revision 0 copy** and issue a stale receipt. The control rejects it.
5. Bob attempts to commit.

SQL 08 and 10 matched the control on all 666 earlier schedules. In each profile, eight of the 30 new orderings exposed their missing revision comparison. A correction that invalidates the evidence would also change the phase and could mask this defect.

## What the generator varies

The [generator](runtime/test_transaction_variants.py) extracts the receipt and publication statements from the store. It enumerates all combinations of four choices. Every design uses the same table constraints, actor tokens, transaction boundaries and journal. Only connections to temporary test databases receive substitutions.

| Bit value added to the SQL ID | Change from SQL 00 |
| ---: | --- |
| 8 | Omit the equality check between the current revision and the reviewer's copy. |
| 4 | Omit the pending-phase requirement at commit. |
| 2 | On receipt conflict, replace the issuer and revision instead of preserving the first receipt. |
| 1 | Publish the new evidence immediately and defer reopening until notification. |

## Results per profile

Both profiles produced the same controlled counts. **Different** counts schedules with any departure from the reference. **Unsafe** counts schedules that exposed an overwritten receipt, a newly issued stale receipt or a visible unsupported approval. A departure can occur before the first safety failure. For example, delaying reopening on a pending ticket changes the phase without necessarily exposing an approval.

| SQL ID | Different | Unsafe in original 666 | Unsafe in added 30 | Unsafe in all 696 |
| ---: | ---: | ---: | ---: | ---: |
| 00 | 0 | 0 | 0 | 0 |
| 01 | 660 | 156 | 0 | 156 |
| 02 | 0 | 0 | 0 | 0 |
| 03 | 660 | 156 | 0 | 156 |
| 04 | 0 | 0 | 0 | 0 |
| 05 | 660 | 156 | 0 | 156 |
| 06 | 36 | 28 | 8 | 36 |
| 07 | 672 | 160 | 8 | 168 |
| 08 | 8 | 0 | 8 | 8 |
| 09 | 668 | 288 | 8 | 296 |
| 10 | 8 | 0 | 8 | 8 |
| 11 | 668 | 288 | 8 | 296 |
| 12 | 272 | 264 | 8 | 272 |
| 13 | 668 | 420 | 8 | 428 |
| 14 | 366 | 344 | 22 | 366 |
| 15 | 686 | 424 | 22 | 446 |

SQL 02 still checks the pending phase. SQL 04 still preserves the first receipt on conflict. Each protection prevents a second reviewer from replacing the first receipt in this experiment. Removing both in SQL 06 exposed 36 failures per profile. Passing here does not establish that either protection can be removed safely in general.

## Reproduce and inspect

From `project/` with the [pinned environment](RECEIPTS.md), choose a fresh output directory.

```sh
python -B validate_stategraph.py ../validation/alternatives-001
```

Open `variants/report.md` under the output directory. The GitHub Actions replay also includes it under `stategraph/variants/` in the research preview evidence.

- `work.json` contains the Lean-generated schedules. Each reviewer reads before committing. The writer follows one of eight programs, including the idle program.
- `sql-00.json` through `sql-15.json` contain the SQL and recovered transitions. The harness also runs eight threaded races per design and profile, seven with the writer acquiring the write lock first. Across both profiles this gives 22,272 controlled executions and 256 live races.
- `findings.json` records the first differing step, first safety failure, live schedule matches and minimum suite for each profile. For example, inspect `profiles.research.variants[8].violations["678"]`.
- `VariantReplay.lean` contains the grouped observations and proofs. `validation.json` records the checked modules and hashes. The findings include a hash for each SQL observation file.

The [exporter](variant_proofs.py) compares the control's first 666 histories with a separate execution of the unchanged store. It groups identical observations within each schedule. The [Lean checker](Tests/TransactionAlternatives.lean) checks complete implementation coverage, connected histories, the first differing prefix and the first safety failure against the observed states. It matches each live history to a controlled run for that implementation. The kernel also checks that the minimum suite covers exactly the designs with observed safety failures. `leanchecker` rechecks the compiled proofs.

These results depend on faithful execution and export of the database observations. They cover this SQL family and workload. They do not prove arbitrary SQL correct, authenticate underlying evidence, validate a scientific conclusion or establish a legal defense.
