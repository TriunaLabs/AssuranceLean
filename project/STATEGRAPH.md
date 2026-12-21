# When can a valid review become an unsupported approval?

A researcher submits a patient manifest and an independent count of 12 for the same run. The review passes its initial checks. Before approval, the count is corrected to 13. The reviewer still has a pending ticket. Can that ticket authorize the original claim?

The synthetic baseline says yes. It checks evidence at preparation and requires a pending ticket for approval. Both requirements hold, yet the approved claim is unsupported. A second failure occurs when a correction arrives **after** approval and the approval remains in force.

The [Lean benchmark](Tests/TemporalAdequacy.lean) tests this deliberately incomplete workflow against the [evidence generator](EVIDENCE-ADEQUACY.md). It does not change the signed ledger or imply that the existing [review desk](RESOLUTION.md) accepted these histories.

The [concurrent study](CONCURRENT.md) splits ticket reads from commits and evidence publication from notification. It searches for unsafe interleavings of two reviewers and a writer.

## What the search discovered

Each example starts empty at tick 16. The search tries every enabled operation, including either order of the two submissions. Preparing a ticket requires the generated checks to pass. Changes to evidence remain legal during and after review. The clock can reach the exclusive deadline at tick 20.

| Profile | A shortest history with an unsupported approval | What the repair does |
| --- | --- | --- |
| Research | Patient manifest → count 12 → prepare → correct count to 13 → approve | Reopens the review and disables the stale approval. |
| Research | Count 12 → patient manifest → prepare → approve → deadline | Reopens the approval when the observation expires. |
| Prior commercial use | Operation 8 → observed effect on build 42 → prepare → move the effect to another transaction → approve | Cancels the ticket because the records no longer describe one transaction. |
| Prior commercial use | Observed effect on build 42 → operation 8 → prepare → approve → withdraw the effect record | Reopens the approval at withdrawal. |

For **each** profile, Lean checked that there were no failures at depths zero through four and exactly 20 at depth five. The two arrival orders combine with five causes and two timings. The causes are a correction to either value, reassignment of the second record to another event, withdrawal of that record and expiry. These are counts of constructed histories. They say nothing about real-world incident rates.

## A minimum repair and an unbounded result

The engine searches all 16 subsets of four phases to decide **when** to monitor evidence. Each candidate must stop every shortest failure and retain both shortest successful approvals. There is one minimum in this family.

- **Pending** — loss of support cancels the ticket. Restoring a record alone cannot revive it.
- **Approved** — loss of support reopens the decision. Approval needs a fresh review.

The two policies satisfy the same preparation and ticket requirements. An [adequacy trial](ADEQUACY.md) proves a disagreement on an admitted history in each profile. Lean also checks recovery after withdrawal, including a successful fresh review, and rejects approval before preparation.

The stronger result comes from induction. The generated gate agrees with the independent joined-record condition for arbitrary keys, values, missing records and times in each profile. Every valid transition of the selected repair preserves support while pending or approved. Consequently **every approved state reachable by any finite sequence of modeled operations is supported**. This also holds at intermediate prefixes. Minimality is relative to the monitor choices. The theorem does not cover external evidence authenticity, concurrency outside the modeled event order, or automatic completion of every review.

## Reproduce

Run from `project/` with the pinned Lean toolchain and Python. Choose a fresh output directory.

```sh
python -B validate_stategraph.py ../validation/stategraph-001
```

The validator compiles and kernel-rechecks the state graph, the evidence examples and the temporal proofs. An independent Python pass checks each exported counterexample against the raw records and compares the baseline and repaired states up to the exact loss of support. Read `report.md` for all 40 histories, `report.json` for every state and `validation.json` for the checked modules and counts. A null state marks a disabled transition and remains null for the rest of that attempted replay.

## Reuse the graph

[Assurance.StateGraph](AssuranceLean/StateGraph.lean) takes an initial state, a finite list of distinct events and a partial step function. A disabled operation returns `none`. The event list bounds discovery. The step function determines replay, including operations outside that list.

- `layer` enumerates all valid histories of a given length. `mem_layer` and `mem_failures` relate enumeration to exact replay.
- `shortest` visits layers in increasing depth and returns all failures in the first failing layer. An empty bounded search leaves deeper histories unresolved. Search cost grows exponentially with depth.
- `trace` exposes the initial state and each prefix. `minimalRepairs` searches policy choices, requires positive controls and returns every cardinality minimum. An empty answer means unresolved, while a single empty set represents a successful policy with no changes.
- `invariant` lifts a verified initial condition and transition proof to arbitrary successful histories. An application supplies the intended support condition and proves preservation for its selected policy.
