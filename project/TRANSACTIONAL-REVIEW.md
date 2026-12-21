# Does a real SQLite review follow the Lean model?

Two reviewers read one supported ticket. One commits while an evidence writer withdraws an observation. Depending on which transaction wins, either the historical receipt survives with a reopened decision or no approval is issued. The store must never expose a new unsupported approval or issue a second receipt.

The [SQLite store](runtime/transactional_review.py) implements the three rules found by the [concurrent search](CONCURRENT.md). It uses the existing workspace, profile and subject scope, plus an episode identifier. It accepts two already interpreted observations from a trusted adapter. It has separate tables from the [signed review desk](RESOLUTION.md) and does not change or authorize that workflow.

## How it works

| Guarantee | Database behavior |
| --- | --- |
| Revision comparison | Reading a pending ticket creates a reviewer-specific copy bound to its evidence revision. The commit statement inserts only from a copy whose revision still equals the current revision. Even a publication with identical values advances the revision. |
| Single consumption | Each episode has one receipt primary key. An accepted commit inserts the issuer and revision, updates the phase, consumes the copy and records the resulting state in one transaction. Failed attempts issue no receipt. |
| Atomic reopening | Publication checks the expected writer revision and appends a new immutable version through the API. The same transaction advances the head, reopens on loss of support and records the result. Notification is optional. Restoration alone cannot renew a spent or reopened ticket. |

Each worker has its own connection to a file in WAL mode with full synchronization. The application uses `BEGIN IMMEDIATE` for changes, including persisting reviewer copies. SQLite serializes those writes. A separate reader can still observe the preceding committed snapshot. Actor identity, evidence authentication and the logical clock are supplied by the caller. The adapter must publish deadlines. This store does not run a wall-clock scheduler.

## Run and inspect the checks

From `project/` with the [pinned Python environment](RECEIPTS.md) and Lean toolchain, choose a fresh output directory.

```sh
python -B validate_stategraph.py ../validation/transactional-001
```

The StateGraph validator first runs the sequential and concurrent model checks. It then uses the Lean-generated schedules to drive the database. Open `sqlite/report.md` within the output directory.

The same command also [generates alternative SQL implementations](TRANSACTION-ALTERNATIVES.md) in isolated test databases. Open `variants/report.md` for the two schedules that distinguish every observed faulty design from the control.

| Per profile | What runs |
| --- | --- |
| 666 controlled schedules | The two reviewers and writer use distinct connections. A fourth connection reads the public snapshot after each operation. The validator compares those snapshots with the journal recovered after closing the connections. |
| 28 live races | Three worker threads start together after both reviewers have read the ticket. In six races the writer holds its transaction open until both reviewers attempt to acquire the SQLite write lock. The other 22 allow the workers to race freely. |
| 4,358 operations | The checker compares the committed state before and after every attempt, including rejected commits. Both research and prior commercial use begin at tick 16 with an exclusive deadline at tick 20. |

The [fault controls](runtime/test_transactional_review.py) abort receipt and publication transactions before journal insertion and verify rollback. They test token isolation, a stale writer, retry after failure and publication of identical values under a new revision. A separate reader checks the old state during a paused publication and the reopened state after commit. These tests use actual SQLite transactions and injected failures. They do not simulate power loss.

## Read the proof boundary

The host recovers per-episode order from `tx_log`, which is written within each transaction. It checks SQLite integrity, foreign keys, version contents, the latest state and the return values. The [exporter](store_proofs.py) encodes observations as closed Lean terms. Duplicate states and transitions share definitions. The schedule order is preserved.

The [Lean checker](Tests/StoreConformance.lean) starts from the model's own initial state, runs the selected policy forward and compares both sides of each observed step. It checks the two records and event IDs, logical time, revision, phase, reviewer copies and exact receipt issuer and revision. It rejects any modeled safety violation. Lean verifies that the controlled operation sequences equal the full generated workload and that every live sequence belongs to it. `leanchecker` independently rechecks the compiled modules.

Keep `reviews.sqlite`, `controls.sqlite`, `observations.json`, `StoreReplay.lean` and `validation.json` together. The validation file records their data and proof hashes. The observed interleavings can differ between runs.

This is a conformance result for observed executions. The unbounded safety theorem belongs to the model. Lean relies on a faithful export, and the database assumes trusted local writers. This test does not prove the SQL implementation correct for every possible execution, authenticate records, establish scientific validity or establish a legal defense.
