# What is the least evidence that could close a review?

The [review desk](RESOLUTION.md) knows the original policy, permitted follow-up records and unresolved dependencies. Its planner derives the available choices and finds every smallest set of new records that would make the requested reviews eligible for sign-off. It can plan for one decision together with its open prerequisites, or for the whole queue.

## Run locally

With the project's pinned Lean and Python environments, use a fresh directory from `project/`.

```sh
python -B validate_minimum_evidence.py ../validation/minimum-001
python -B runtime/demo_minimum_evidence.py ../validation/minimum-001 --verify
```

The first command builds the planner, exercises the host and Lean controls, runs the two synthetic profiles, replays signed records in a fresh in-memory ledger and checks the generated Lean module. The second command reproduces the report and Lean source using the saved public keys and signed packets. It does not require any signing key.

- `report.md` summarizes the choices. `report.json` includes all ties, the frozen journal facts and the order in which reviews can be signed.
- `MinimumReplay.lean` checks each exact result against the frozen inputs. `validation.json` records kernel checks.
- `signed-inputs.json` contains the source records, simulated reviewer signatures and public keys for local replay.

## Reading the results

The same search works with [automatically derived obligations](OBLIGATIONS.md). That workflow supplies the failed evidence groups and their permitted alternatives directly from the graph and catalogue.

Use `desk.minimum_evidence()` on a [ReviewDesk](runtime/resolution.py). No proposed bundle is needed. Each decision in `decisions` has an evidence count including all its open prerequisites. `joint` considers the union, counting a shared observation once. To skip the combined calculation pass `joint=False`.

| Status | Meaning |
| --- | --- |
| `add-evidence` | Each list in `plans` is a complete minimum. Obtain the records in one list. |
| `ready-for-review` | The only minimum is the empty set. Required sign-offs still apply, in the returned order. |
| `infeasible` | No subset of the permitted additions works at this tick. Check for a live challenge, unavailable renewal or unconfigured rule. |
| `budget-exceeded` | The full search would exceed the specified subset budget. No claim of impossibility or optimality is made. |

The budget defaults to 4,096 subsets per query and can be changed with `budget=`. With n unused pins the search considers 2ⁿ subsets. It minimizes the number of distinct signed support records. It does not estimate cost, elapsed time or the likelihood of obtaining an observation.

## Where the choices come from

1. The [host](runtime/minimum_evidence.py) catches up due monitor events, verifies the journal and reconstructs the outstanding reviews and signed prerequisite receipts. It freezes the knowledge sequence and tick in a transaction. The search itself runs after the lock is released.
2. [Lean](AssuranceLean/MinimumEvidence.lean) collects the exact pins allowed by the original and follow-up groups. Each unused pin can supply one hypothetical active observation at the frozen tick. Previously submitted evidence stays in the journal, including expired records, retirements and challenges. A used revision cannot be submitted again as fresh evidence.
3. The planner checks each subset with the existing resolution eligibility predicate for the target and its open prerequisites in dependency order. The general membership theorem characterizes every returned set by sufficiency and the absence of any smaller sufficient subset. The empty-result theorem covers infeasibility.
4. The [example](runtime/demo_minimum_evidence.py) chooses a deterministic member of each tied minimum, supplies actual signed synthetic packets, asks for a new plan and checks that zero more records are needed. It then signs each review in order and independently replays the receipts.

An observation in a plan is a request for evidence. The search never inserts a hypothetical record into the evidence ledger or approves a decision. New records, time boundaries or approvals can change the answer. Recompute against the latest queue and use the ordinary review gate at commit.

## Limits

The approved policy still determines what evidence is admissible. The program cannot infer from the names of claims which observations should count. This demonstration uses the existing illustrative research and prior-use policies, including the explicitly permitted renewal and inspection revisions. The minimum is conditional on the specified scope, available record types, knowledge sequence and tick. The planner assumes the selected records can be supplied with valid signatures and intervals. An unavailable observation may make a theoretical plan impractical.

Lean checks the finite search and modeled eligibility. The host verifies signatures and maps the actual history and dependency graph to those inputs. The synthetic reviewer is separate from evidence producers. Neither example establishes an external scientific or legal conclusion.
