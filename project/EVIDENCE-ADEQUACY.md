# Can an approved review leave a claim unsupported?

A research reviewer approved a scoped analysis. Does that establish that an independent rerun reproduced a patient count of 12? The review checks a population, a method and a measurement. The proposed statement adds a claim about the **same rerun**. A patient manifest for one run and a count of 12 for another leave that statement unsupported.

The prior commercial use example asks a similar question. A packet with evidence of deployment, configuration, purpose and execution passed review. Can we also tie a commercial transaction for operation 8 to an independently observed feature effect on build 42? Two records about different transactions leave that link open.

These are stronger, synthetic claims. Neither signed receipt asserted the new statement. The study tests the risk of using review approval alone to release it. No historical review, trust root or live policy changes.

See [StateGraph and temporal adequacy](STATEGRAPH.md) for what happens when support changes during or after review.

## Reproduce

From `project/`, use the pinned Lean toolchain and [Python environment](RECEIPTS.md). Choose a fresh output folder. The first command creates new signed synthetic histories. The second shows how to reuse a verified [obligations replay](OBLIGATIONS.md) read-only.

```sh
python -B validate_evidence_adequacy.py ../validation/claims
python -B validate_evidence_adequacy.py ../validation/claims-again --source ../validation/claims/history
```

Read `report.md` for the counterexamples and `report.json` for the records, successful checks and every unsupported approval. Keep the source history with the output. `Discover.lean` runs the search, `EvidenceReplay.lean` checks its answers and `validation.json` records the kernel checks and hashes.

## How the candidates are generated

The [Lean generator](AssuranceLean/EvidenceCandidates.lean) takes a structured claim and an ordered evidence schema. Each claim term gives a measure, an expected value and an event variable. Each source gives its name, the measure it reports and the space in which its keys identify events. In a fixed subject and snapshot, the same variable denotes the same event.

| Claim | Terms sharing a variable | Evidence sources | Key space |
| --- | --- | --- | --- |
| Research | cohort = 1, count = 12 at `rerun` | Cohort manifest, independent count | run |
| Prior commercial use | operation = 8, build = 42 at `purchase` | Commercial record, independent effect record | transaction |

For each term, `generate` resolves a single source and emits presence and value checks. For each pair of resolved terms sharing a variable, it emits an ID comparison. The schema determines the column positions. A source outside the claim contributes no checks. Empty claims, repeated measures, missing or ambiguous sources and incompatible key spaces produce errors. A missing record in an otherwise valid schema simply fails its checks.

In the [controls](Tests/EvidenceAdequacy.lean), changing the requested count changes the generated comparison. Reordering and adding a third source produces three pairwise joins. Removing the shared event variable eliminates the join candidate and leaves no repair for the original same-run reference condition. This last check tests the independence of the reference from the generator.

## What the engine found

Each side can be absent, or carry one of two values under either of two keys. The 25 combinations include two supported cases. Review alone would admit all 25. The unique minimum blocks the 23 unsupported ones and retains both supported ones in each profile.

| Missing check | Research case admitted without it | Prior commercial use case admitted without it |
| --- | --- | --- |
| Scope of the first record | The run used the pooled cohort and returned 12. | The transaction concerned operation 9 and produced the effect on build 42. |
| Content of the second record | The patient run returned 13. | The effect for operation 8 was observed on build 41. |
| Common event | The patient manifest is from run 1 and the count of 12 is from run 2. | Operation 8 appears in transaction 1 and the effect on build 42 in transaction 2. |

Each example generates five candidate checks. The two value checks already require records to exist, so the two standalone presence checks are redundant. The common event check prevents a false match between individually plausible records. The earlier hand-written catalogue included an arbitrary restriction to key 1. No term in either claim warrants that restriction.

## What Lean checks

1. The [validator](validate_evidence_adequacy.py) verifies the signed histories with the host and selects the named tick-16 review in each profile. Lean recomputes closure from the original graph, follow-up requirements and evidence at that cutoff. The later expiry at tick 20 stays in the history.
2. The [shared engine](AssuranceLean/EvidenceAdequacy.lean) compares two implementations of a claim release policy. Both require review approval and preserve every supported approval. One accepts on approval alone. The other also requires support. An [adequacy trial](ADEQUACY.md) finds a disagreement on an admitted input.
3. Lean recomputes the catalogue from each claim and schema and checks the search over all 32 subsets. A proposal may use the original decision and selected checks. Support labels are for scoring only. The minimum search requires a positive control and exact agreement on every probe. It returns all tied minimum sets. An empty result means no certified repair, while a single empty set means no additions are needed on these samples. This validator expects a unique minimum for each benchmark.
4. For each selected check, a second trial retains the other selected checks and finds a failing case. Lean also checks that a supported case looks identical on **all four remaining checks** and the review outcome. Any deterministic classifier using only those inputs would have to give the same answer for both cases.
5. A separate theorem proves that the discovered policy is equivalent to requiring approval and a matching joined record for any numeric keys and values in the two-record model. This includes absent records and denied reviews. The validator audits the generated theorems for disallowed axioms, records their names and runs `leanchecker` on the modules. See the [Rattle review](RATTLE-EVIDENCE.md) for the proof boundary.

## Adapting the study

Supply a structured claim, its source schema, an independent meaning for support and a generator of plausible records. Call `generate schema claim` for candidates and `evaluate schema claim data` for checks passed by each record layout. Handle any binding error before searching. Construct a `Probe` per case with a distinct index, the original review outcome, the independently evaluated support label and the passing checks. Pass the generated catalogue to `repairs`. Use `omission` and `isolates` to explain each proposed change. The search cost grows exponentially with the catalogue size.

The original graph alone cannot express which stronger statement someone intends to make. The examples assume at most one record per side and meaningful shared identifiers within a fixed subject. They assume authentic, current and independent observations for the hypothetical records. They do not establish those facts, scientific validity, commercial use or a legal defense. A real policy change would require a reviewed specification and trustworthy evidence sources.
