# What is the smallest repair for each faulty transaction?

The [SQL experiment](TRANSACTION-ALTERNATIVES.md) found 13 faulty designs. AssuranceLean synthesized **17 minimum repairs per profile**. Seven designs need one change, five need two changes and one needs three. Four designs have two equally cheap repairs. Lean checked that every cheaper candidate fails and every tied minimum is present.

The two profiles were searched separately. Research requires cohort 1 and count 12 on one run. Prior commercial use requires operation 8 and an observed effect on build 42 in the same transaction. Both use synthetic evidence and produced the same repair table.

The same command also runs a [search that derives edits from the failing statements](STRUCTURAL-REPAIRS.md). Its separate report in `structural/report.md` includes two additional ways to prevent replacement of a receipt.

## One defect, two repairs

Consider SQL 06. Alice and Bob read a supported ticket. Alice commits. Bob commits and **replaces Alice's receipt**. Counting receipts still returns one.

The search found two ways to fix this with one edit.

| Change at commit | Result when Bob tries to commit | Target |
| --- | --- | --- |
| Require the pending phase | Alice has already changed the phase to approved, so the insert selects no row. | SQL 02 |
| Preserve the first receipt on conflict | The primary key is already occupied, so the insert leaves Alice's receipt untouched. | SQL 04 |

Restoring both protections would also work. It costs two edits. The experiment leaves the original store's protections in place.

## All minimum repairs

One edit toggles one of the four choices below. The cost counts changed choices, even when two edits affect the same SQL statement. All four choices may change in either direction.

- **Revision** compares the reviewer's copy with the current evidence revision at commit.
- **Pending** permits the insert only while the ticket is pending.
- **Preserve** keeps the original receipt on a primary-key conflict.
- **Atomic** reopens the decision in the transaction that publishes unsupported evidence.

| Faulty SQL | Minimum edits | Changes and resulting SQL |
| ---: | ---: | --- |
| 01 | 1 | Atomic → 00 |
| 03 | 1 | Atomic → 02 |
| 05 | 1 | Atomic → 04 |
| 06 | 1 | Pending → 02 or Preserve → 04 |
| 07 | 2 | Pending + Atomic → 02 or Preserve + Atomic → 04 |
| 08 | 1 | Revision → 00 |
| 09 | 2 | Revision + Atomic → 00 |
| 10 | 1 | Revision → 02 |
| 11 | 2 | Revision + Atomic → 02 |
| 12 | 1 | Revision → 04 |
| 13 | 2 | Revision + Atomic → 04 |
| 14 | 2 | Revision + Pending → 02 or Revision + Preserve → 04 |
| 15 | 3 | Revision + Pending + Atomic → 02 or Revision + Preserve + Atomic → 04 |

### Why SQL 15 needs three edits

There are 11 cheaper choices, including leaving SQL 15 untouched. Each has a counterexample in the [two diagnostic schedules](TRANSACTION-ALTERNATIVES.md#the-minimum-regression-suite).

| Cheaper SQL IDs | Witness | First failure in that schedule |
| --- | --- | --- |
| 06, 07, 14, 15 | Schedule 7, step 4 | Bob overwrites Alice's receipt. |
| 03, 05, 09, 11, 13 | Schedule 7, step 5 | A cohort or operation correction leaves an unsupported approval visible until notification. |
| 10, 12 | Schedule 678, step 4 | Alice issues a receipt from an obsolete revision after identical evidence is republished. |

The two three-edit repairs prevent all three defects. SQL 00 also passes but would require four edits from SQL 15.

## How the check works

1. The [synthesizer](runtime/test_transaction_repairs.py) checks the SQL catalog against the store's statement generator and the original observation hashes. Starting from each failing design, it applies every edit subset at increasing cost until it finds a passing level. It keeps all ties. Candidates must match the reference at **every step of all 696 schedules** and have no safety failure.
2. The [Lean checker](Tests/TransactionRepairs.lean) independently derives eligible IDs from the checked execution matrix, computes the changed choices for each destination and compares every eligible distance with each proposed cost. It checks the exact list of sources, edits and tied destinations, the complete cheaper candidate lists and an observed failing step for every rejected design.
3. The 17 repairs produce three distinct pairs of SQL statements. Each target runs in its own fresh SQLite database. Across both profiles the replays add **4,176 controlled executions and 48 live races**. Lean compares every new controlled history to the reference model and checks every race against an exact controlled history of the repaired target.
4. The [exporter](repair_proofs.py) generates closed Lean terms and proofs. The validator runs `leanchecker` on the compiled modules before saving the report.

The proof covers the stated cost, SQL family and observations. Execution of the SQL, its mapping to the four choices and the fidelity of the exported histories remain host assumptions. No repair is applied to a production database. Passing these synthetic workflows cannot establish a research result or a legal defense.

## Reproduce

Run from `project/` with the [pinned environment](RECEIPTS.md) and a fresh output directory.

```sh
python -B validate_stategraph.py ../validation/repairs-001
```

Open `repairs/report.md` in the output. In the GitHub Actions evidence archive the same file is under `stategraph/repairs/`.

- `repairs.json` contains every source, cost, edit set, destination, cheaper candidate ID, original failure witness and resulting SQL.
- `repaired-00.json`, `repaired-02.json` and `repaired-04.json` contain the fresh observations.
- `RepairReplay.lean` imports the original `variants/VariantReplay.lean` certificate. Keep both directories together with their `validation.json` files.
