# What changes when evidence changes?

A research reviewer accepts an analysis on a patient cohort. A later audit reports pooled data. In a second case, a reviewer finds evidence of a historical software operation, then receives a configuration record challenging whether the feature ran. Which decisions need review, and what was known at the time?

The two synthetic profiles use the same [Lean evidence gate](AssuranceLean/Revalidation.lean), [SQLite journal](runtime/revalidation.py) and [replay](runtime/demo_revalidation.py). The research review concerns a scoped statement. The prior-use review concerns a packet for counsel. A ready result means the modeled record requirements are met. Neither workflow publishes a claim, determines a legal outcome or authorizes external action.

The [review and resolution workflow](RESOLUTION.md) follows these decisions through signed review. It shows which inspections are still needed after the original evidence becomes ready again.

## Run locally

From `project/`, use the pinned toolchain and [Python environment](RECEIPTS.md). Choose a fresh directory.

```sh
python -B validate_revalidation.py ../validation/evidence-001
python -B runtime/demo_automatic_revalidation.py ../validation/evidence-001/automatic --verify
python -B runtime/demo_revalidation.py ../validation/evidence-001 --verify
```

Open `automatic/report.md` for the live worker demonstration and `report.md` for the separate historical comparisons. Each has an accompanying `report.json` with decision paths and record references. The first command builds the gate, checks proofs, runs the controls and both demonstrations, then verifies each again from a read-only database. The remaining commands repeat just the verification. Each fixture saves its own database, public keys and reports together. The temporary signing keys are discarded.

## Which decisions reopen automatically?

The [worker demo](runtime/demo_automatic_revalidation.py) records three reviews per subject and starts a worker on a separate connection for each. Each producer sends one signed challenge twice to simulate a delivery retry. After that the producer only advances a controlled clock. No caller supplies affected rules, comparison windows or expiry jobs.

| Tick | Cause | Research | Prior commercial use |
| ---: | --- | --- | --- |
| 12 | Challenge arrives | A pooled measurement challenges the patient result. The analysis, statement review and alternative reopen. | An audit reports a disabled feature. Historical practice, the counsel packet review and the alternative reopen. |
| 15 | Challenge ends | All three are ready for review again. | All three are ready for review again. |
| 20 | Primary observation expires | `scoped-analysis@1` and `conditional-statement-review@1` reopen. | `historical-practice@1` and `counsel-packet-review@1` reopen. |
| 30 | Backup expires | Only `alternative@1` reopens. | Only `alternative@1` reopens. |

All six original receipts still replay. The archive only references the decision, so none of these events recheck it. The separate historical replay below also considers what would have happened with a replacement at tick 18.

## Run the worker in a local application

Use one SQLite connection per thread. The writer and worker share a database file, policy, roots, gate and clock. From Python with `runtime/` on the import path, the integration takes this form.

```python
from contextlib import closing
import sqlite3
from revalidation import Ledger

def serve(path, policy, roots, stop):
    with closing(sqlite3.connect(path, timeout=30)) as db:
        ledger = Ledger(db, policy, roots)
        ledger.monitor.run(stop, poll_seconds=1.0)

# On the producer connection, establish the baseline before taking new records.
writer = Ledger(connection, policy, roots)
writer.monitor.enable()
writer.append(signed_packet)
state = writer.monitor.latest()
if not state["overdue"]:
    print(state["open"])
```

Run `serve` in an application worker with a `threading.Event` for `stop`. Setting that event stops the loop. By default the worker expects integer Unix seconds. For simulation, supply a callable `clock` and a distinct `clock_id` to every ledger for that scope. Enabling a watch is durable and idempotent. The baseline evaluates every rule, including intermediate requirements. Initially missing evidence blocks readiness without generating a reopening.

- **Arrival.** A successful new append and its rechecks commit together. The reverse index follows changed pins through hard dependencies. A failed gate rolls back the append, so the producer must retry it. An identical delivery returns the original sequence.
- **Time.** The worker waits for the next start or expiry, polling for a newly scheduled deadline at the configured interval. A SQLite write transaction serializes competing workers and producers. It groups simultaneous boundaries and visits missed ticks in order on restart. Boundaries at the arrival tick are processed before the new record. When no worker is running, the next new append or restart catches up.
- **Review.** `latest()` only reads the saved state. Treat an overdue view as stale. `rechecked`, `reopened` and `becameReady` describe the last batch. `open` tracks previously ready decisions still blocked. A return to readiness clears the evidence blocker without issuing a new receipt. On a watched scope use `ledger.commit(token, ticket)` for a fresh check against the worker clock. An explicit historical tick cannot backdate a new receipt.
- **Audit.** `ledger.monitor.audit()` replays all batches including the baseline with full Lean evaluations. It checks the scope, order, journal prefixes, deadlines, decision changes and stored paths. The evidence journal and batch history are local and unanchored. The host supplies arrival times and executes the schedule.

## Read the replay

| Event | Effect on the original review |
| --- | --- |
| Observation absent or before tick 10 | No usable evidence. An observation on another subject cannot fill the gap. |
| Tick 12, with the evidence then available | Ready. The journal retains a receipt with its exact knowledge sequence. |
| Late challenge effective on [11, 15) | Reevaluating tick 12 now gives conflicting evidence. The original receipt still replays. |
| Tick 15 | The challenge ends. The original observation still applies. |
| Tick 20 without a replacement notice | The original expires. The separate policy accepting an alternate source stays ready. |
| Signed replacement with retirement effective at tick 18 | The old pin is superseded starting at 18. Only a rule explicitly referencing the successor can rely on it. |

Expiry and retirement are independent comparisons at distinct knowledge cutoffs. The sequence orders records within one workspace, profile and subject. The tick is the effective time being queried. Historical queries filter by both. A live challenge takes precedence even when retirement overlaps it. When the challenge ends, the retired revision remains superseded and a valid alternate source can support the group again.

## Shared contract

- A pin contains the workspace, profile, subject, predicate, source, positive revision and artifact digest. A policy defines required groups of alternative pins. A group needs active support and no active challenge to any of its pins. The policy requires every group. Empty policies, mixed predicates and hard dependency cycles are rejected.
- Policy dependencies propagate through `requires`. A `mentions` link supplies no support and never reopens a decision. The in-memory index follows affected pins through reverse edges. The runner compares indexed changes with a full evaluation, including restoration and surviving alternatives. A recheck need not change the verdict.
- The journal stores signed events, exact predecessor hashes and idempotency keys. The pinned local roles are producer, observer, challenger and replacement authority. A signed replacement links two previously observed revisions from the same source and predicate. A later revision alone never rewrites a decision.
- `ledger.inspect(rule, tick)` produces a proposed local receipt. `ledger.commit(token, ticket, tick)` holds a write transaction while reconstructing the original view and reevaluating current evidence. It rejects stale, unsupported or altered inputs. An unrelated change can advance the sequence without affecting the decision. A retry with the same token and ticket returns the original receipt, never a renewed authorization.
- `ledger.snapshot(tick, cutoff)` reconstructs a view. Omit the cutoff for hindsight. `ledger.changes((oldSeq, oldTick), (newSeq, newTick))` returns rechecked, reopened and restored decisions with the new evidence paths. `ledger.replay(token)` checks the saved receipt against its original journal prefix.

## Assurance boundary

Lean characterizes supported evidence, including scope, cutoff and half-open validity. It proves that retirement blocks the old pin, that future and unrelated records preserve prior assessments, and that readiness requires nonempty, supported, uncontested groups. The [adequacy study](Tests/RevalidationControls.lean) exhibits two policies satisfying support and progress that disagree when positive and challenging evidence coexist. Adding the challenge veto determines readiness for every list of status groups.

The host authenticates the event, checks its declared role, expands the graph and supplies the time. Those operations, the database, faithful collection and observation independence remain trust assumptions. Different signing keys alone cannot establish independent collection. The examples use predeclared policy revisions and hash the UTF-8 bytes of short synthetic observations. A policy, trust-root or engine change requires a new reviewed scope or migration. The local hash chain and receipts have no independent external anchor. A party able to replace the database, roots and report together could replace the history. A surviving alternate observation is modeled evidence, not proof of scientific replication or of commercial use.

The [time stability proof](AssuranceLean/AutomaticRevalidation.lean) establishes that readiness cannot change between ticks at a fixed journal cutoff if no visible record on any required pin crosses a start or expiry. The Python worker, SQLite transactions, clock and scheduling latency remain outside the proof. The local worker must be running for unattended expiry handling. The demo stops its workers on completion and installs no background service.
