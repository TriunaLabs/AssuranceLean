# Deriving evidence obligations from requirements

The [review desk](RESOLUTION.md) can derive follow-up obligations directly from the original policy and the signed evidence history. For each previously ready decision that loses support, the default inference rule calls for a fresh check of **each failed evidence group** reachable through `requires`. The rule preserves the original alternatives. It excludes unaffected groups and `mentions` links.

This is a review policy choice. The original graph determines which premises failed and which decisions depend on them. The need for a fresh inspection comes from the inference rule. A requirement for an independent transaction record, a new experiment or a corrected statement has to appear in the policy if it is to be enforced. The earlier explicit review plans remain available.

To test whether a claim needs additional premises beyond this graph, run the [evidence adequacy search](EVIDENCE-ADEQUACY.md) on the same signed history.

## Run the examples

From `project/`, with the pinned Lean and [Python environment](RECEIPTS.md), choose a fresh directory.

```sh
python -B validate_obligations.py ../validation/obligations-001
python -B runtime/demo_obligations.py ../validation/obligations-001 --verify
```

The validator builds the gates, tests the inference and review behavior, generates two signed histories and reconstructs them read-only. It compiles and kernel-checks the generated replay. The second command repeats the read-only reconstruction. Keep `evidence.sqlite`, `trust.json`, `report.json`, `report.md`, `ObligationReplay.lean` and `validation.json` together.

## What the graph implies

The [demo](runtime/demo_obligations.py) uses the original [research and prior-use policies](runtime/demo_revalidation.py). Both examples start with three signed reviews. A second dispute adds the shared context rule to the review queue.

| Tick | Research | Prior commercial use |
| ---: | --- | --- |
| 12 | A pooled-cohort challenge affects the patient result. | A configuration audit challenges the execution observation. |
| 13 | A second challenge disputes the analysis method. | A second challenge disputes the enabled configuration. |
| 15 | The result challenge ends. The method challenge remains. | The execution challenge ends. The configuration challenge remains. |
| 16 | The smallest shared set is a fresh method check and a fresh patient result from the observer. | The smallest shared set is a fresh configuration check and a fresh execution observation. |
| 20 | The original patient result expires. The analysis and statement review reopen. | The original execution observation expires. Historical practice and counsel packet review reopen. |

At tick 13 the context has one obligation. The direct decision, dependent review and alternative route each have two. Those seven paths share two observations. Only the alternative route permits the backup, so choosing the observer covers all affected decisions. The archive has a reference to the result but does not depend on it. No new evidence is requested for its unchanged premises.

The follow-ups are distinct from the original evidence. At tick 20 the original policies pin revision 1, so a fresh check cannot substitute for an expired original. A separately reviewed policy change or a different decision revision would be needed. This differs from the [earlier planner example](MINIMUM-EVIDENCE.md), which explicitly permitted renewal options.

## Use in an application

```python
desk = ReviewDesk.from_graph(ledger, reviewer_public_key, catalog=available_pins)
reviews = desk.queue()
plans = desk.minimum_evidence()
```

Use a watched ledger. The catalogue is a flat inventory of possible exact observations, with no assignments to decisions. Omit it to inspect symbolic obligations before matching any sources. The graph and available inventory are pinned when the desk is created. Changing a pinned catalogue or switching between an explicit and derived plan requires a separate reviewed scope or migration.

- Each `obligations` entry includes the rule path, original group, matched options, discovery batch and contributing evidence events. An empty options list is an unmet obligation. It cannot authorize closure.
- Lean matches the same workspace, profile, subject, predicate and source. A candidate needs a later revision and different artifact digest from the original records on its stream. The example generates an illustrative inventory across all streams, including unaffected ones. Matching a pin does not establish observation quality or source independence.
- Obligations persist after a temporary challenge clears. A new failed group while review is pending extends the case and advances the freshness cutoff for the combined review. A signed closure whose support later lapses reopens the affected decisions. Each new review still needs current original evidence, post-opening signed observations, closed prerequisites and a separate reviewer signature.
- The [minimum planner](runtime/minimum_evidence.py) and [closure gate](AssuranceLean/Resolution.lean) consume the same derived groups. The planner counts distinct records once across repeated paths. A plan cannot resolve a live veto or issue reviewer approval.

## What Lean checks

[Lean inference](AssuranceLean/Obligations.lean) expands the raw graph with a depth bound equal to its node count. The host rejects cycles and unknown references. The recursive path theorem characterizes each expansion as a local group or an inherited group from a required parent. The derivation theorem includes exactly failed paths. The option theorem characterizes the full set of matching records, including the empty set. The host compares the expanded paths and failure status with the existing monitor.

The generated proofs evaluate every node in both graphs at four journal boundaries. The two minimum-set theorems and eight closure theorems recompute the follow-up groups from the original graphs at tick 13. The host supplies authenticated facts, timing, episode history, approval flags and review order. The proof checks those modeled inputs. The examples are synthetic and establish no scientific claim or legal outcome.
