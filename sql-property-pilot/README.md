# SQL property ledger pilot

Run the setup and validator in the [root guide](../README.md). The validator writes five states to `validation/sql/summary.json`.

| Candidate | Expected adapter evidence |
| --- | --- |
| Released SQL | CURRENT |
| Equivalent SQL with an explicit integer cast | STALE until replay |
| Same edited SQL after passing both controls | CURRENT |
| Different SQL paired with the previous replay | STALE |
| Faulty charge after replay | FAILED |

The proof remains current across these SQL-only changes. Changed proof or runtime dependencies invalidate the paired adapter evidence. The ledger trusts the local operator, toolchain, installed Python environment and evidence directory. Its baseline is a local measurement of the checkout.

To inspect the altered SQL using the evidence the validator just created, run from the repository root:

```powershell
$py = ".\.venv\Scripts\python.exe"
& $py -B sql-property-pilot/ledger.py status --baseline validation/sql/baseline --sql validation/sql/incorrect.sql --run validation/sql/faulty-sql-run
```

To try your own SQL-only edit, copy `project/adapters/payment.sql` to a new file. Keep the charge expression in the form recognized by the paired mutation. Use a fresh output directory:

```powershell
Copy-Item project/adapters/payment.sql validation/candidate.sql
& $py -B sql-property-pilot/ledger.py replay --baseline validation/sql/baseline --sql validation/candidate.sql --out validation/my-replay
```

Exit 0 from replay indicates that both controls passed. Exit 1 with a recorded FAILED verdict means the candidate itself violated the modeled property. An evidence or build error prints a diagnostic. For a new local baseline, use `ledger.py init --out validation/new-baseline` with the original SQL in place.

Inspect the checked rows in `validation/sql/new-sql-run/result.json`. The positive and negative stores have separate signed fixtures for tenant `demo` and attempt `sql-accept`. To inspect the rejected attempt directly:

```powershell
& $py -c "import sqlite3; db=sqlite3.connect('file:validation/sql/new-sql-run/negative/service.sqlite?mode=ro',uri=True); print(db.execute('SELECT effect,units FROM application_events WHERE tenant=? AND attempt=?',('demo','sql-accept')).fetchall())"
```

The expected result is an empty list. The staged 18/17 pair appears in the negative candidate observation in the JSON report.
