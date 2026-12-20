# What changes when evidence changes?

A research reviewer accepts an analysis on a patient cohort. A later audit reports pooled data. In a second case, a reviewer finds evidence of a historical software operation, then receives a configuration record challenging whether the feature ran. Which decisions need review, and what was known at the time?

The two synthetic profiles use the same [Lean evidence gate](AssuranceLean/Revalidation.lean), [SQLite journal](runtime/revalidation.py) and [replay](runtime/demo_revalidation.py). The research review concerns a scoped statement. The prior-use review concerns a packet for counsel. A ready result means the modeled record requirements are met. Neither workflow publishes a claim, determines a legal outcome or authorizes external action.

## Run locally

From `project/`, use the pinned toolchain and [Python environment](RECEIPTS.md). Choose a fresh directory.

```sh
python -B validate_revalidation.py ../validation/evidence-001
python -B runtime/demo_revalidation.py ../validation/evidence-001 --verify
```

Open `report.md` for the decisions and `report.json` for their exact dependencies, signed-event references, policy and engine digests, and checkpoints. The first command builds the non-default gate, checks the proofs, runs negative controls, generates the fixtures and verifies them again from a read-only database. The second command repeats just that verification. Keep `roots.json`, `evidence.sqlite` and the reports together. The local fixture creates temporary signing keys and saves only public keys.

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

The library reevaluates on demand. It does not schedule background expiry jobs or contact an external service.
