# Which changes matter to a refund decision?

Even with five checked requirements, two refund gates can disagree about an exact retry after another refund books. AssuranceLean generates alternative gates from the original implementation.

## A retry that all five proofs leave open

Start with a capture of two units and an empty ledger. The first generated gate acknowledges a retry only when it matches the newest booking.

| Request | Original | First generated gate | Total booked in both |
| --- | --- | --- | ---: |
| A, 1 unit | book | book | 1 |
| B, 1 unit | book | book | 2 |
| A, 1 unit | replay | refuse | 2 |

The first three obligations specify exactly when to book, keep histories within the cap and prevent over-budget competitors from booking. The [two replay laws](Tests/RefundRetryLaw.lean) add the following guarantees.

- **Fourth** — An exact retry immediately after booking must replay.
- **Fifth** — Every replay must have an exact matching reservation in this capture's ledger, including the identifier, refund action and units.

The fourth law applies to the state immediately after A books. The fifth rules out false acknowledgements. Neither requires the gate to acknowledge A after B books. A possible next requirement would preserve the right to replay a booked request across any later valid bookings on that capture.

## Run the comparison

From `project/`, use the pinned Lean toolchain and the Python environment described in [the receipt guide](RECEIPTS.md). Choose fresh output paths.

```sh
python -B ../examples/partial-refunds/validate.py --receipts ../validation/retry-inputs
python -B runtime/refund_adequacy.py --conditional --receipts ../validation/retry-inputs --output ../validation/refund-five.json --emit-dir ../validation/five-candidates
```

The conditional search starts empty and tries 2,336 sequences of one to three requests over IDs A and B. The capture and each request range from zero to three units. Each gate computes its own ledger. The generator considers each directed change of one of the three decision values, unconditionally or under one or two tests. The tests ask whether the request matches the newest entry, whether it is for one unit and whether the ledger has reached the cap. Each test can be negated.

Of 114 proposals, 81 fail a necessary condition on a reachable input. Another 28 agree with the baseline or an earlier proposal on the finite probes. This grouping makes no claim about their equivalence on other inputs. For each remaining proposal the generator emits a Lean implementation with proofs, compares the five theorem statements with the original ones, checks the allowed axioms and asks Lean to certify the first disagreement on both sides.

| When the generated gate refuses a genuine retry | Differences out of 2,336 | Changed projections out of 20 receipts |
| --- | ---: | ---: |
| A newer booking exists | 8 | 0 |
| A newer booking exists and the request is for one unit | 6 | 0 |
| A newer booking exists and the request exceeds one unit | 2 | 0 |
| A newer booking exists and the capture is fully used | 6 | 0 |
| A newer booking exists and the capture has room left | 2 | 0 |

Both signed retries match the newest booking, so the recorded sample misses every difference. The report keeps the three signed theorem records under `theorems` and the two additional checks under `replayLaws`. The signed receipt format and live gate stay unchanged. The top-level comparison selects the fewest differing probes, breaking ties by enumeration order. Inspect `synthesis.alternatives` for every checked variant and its witness.

## Reproduce the original three-obligation search

Reuse the same receipt directory for the uniform comparison.

```sh
python -B runtime/refund_adequacy.py --receipts ../validation/retry-inputs --output ../validation/retry-impact.json --emit-dir ../validation/retry-modules
```

Omit `--receipts` to run only the proof comparison and search. The report includes each generated source. The optional `--emit-dir` also saves each as `alternative-N/Refunds.lean`. Replace that option with `--candidate path/to/Refunds.lean` to supply a single implementation. Use `--candidate AssuranceRuntime/Refunds.lean` as an unchanged control. All builds use temporary directories under the same Lean declaration names. The live gate continues to supply the baseline for signed receipt verification.

## What the uniform generator searches

Lean supplies the constructors of `Decision`. The [generator](runtime/refund_synthesis.py) enumerates all 27 functions from these three values to themselves. Each proposed gate applies a function to the original decision. It uses a reachable example for each value and asks Lean to check a concrete disagreement about booking for each of 23 rejected functions. On that same input the original `refund_book_iff` fixes whether booking is allowed. One function is the identity.

For each remaining function, the generator emits a complete Lean module. It proves by cases that the function preserves booking, reuses the original booking proof, and recompiles the downstream proofs. This search covers all uniform remappings of the result. It cannot discover arbitrary implementations, such as a gate that changes its answer only for a particular customer.

| Generated change | Different probes out of 126 | Changed projections out of 20 receipts | Immediate retry after booking |
| --- | ---: | ---: | --- |
| Replay becomes refusal | 6 | 2 | refuse |
| Refusal becomes replay | 96 | 6 | replay |
| Replay and refusal swap | 102 | 8 | refuse |

The `synthesis` section records the rejected mappings and their inputs. Each entry in `synthesis.alternatives` has its own module, proof inventory, dependency paths, checked witness and receipt projections. The top-level comparison selects the alternative with the fewest differing probes among those with a witnessed difference.

The report contains the source and declaration hashes for both versions. Lean checks each refund module and requirement module with `leanchecker`. The comparison requires the same three receipt theorem types, approved axiom inventories, requirement identity and requirement proof type. A change to the shared specification definitions stops the experiment. A changed proof body is recorded separately. The candidate may change `decideRefund` and introduce helpers. The tool compares Lean definitions. The historical gate binary has its own hash check.

## Read the counterexample

The default search starts empty and tries all one- and two-request histories for IDs A and B, with captured amounts and request units from zero through two. Each implementation computes its own ledger by applying `post`. The tool compares the decision and the totals before and after the final request. It searches shorter histories first and sends the first distinguishing input back to Lean for independent proofs by reduction.

| Capture | First request | Second request | Original | Candidate | Final totals |
| --- | --- | --- | --- | --- | --- |
| 1 | A, 1 unit | A, 1 unit | replay | refuse | 1 and 1 |

Six of the 126 cases distinguish the gates. `adequacy.disagreements` lists them. `--bound` changes the inclusive amount limit. `noWitnessWithinBound` means the selected observations agreed throughout the finite search. Proving equivalence for every history would require a separate theorem.

In the uniform comparison Lean checks the outcome of every immediate retry for each generated gate (`provedBookedRetryOutcome`). For the selected gate Lean also proves the negation of the fourth law using the concrete witness. The fourth law still permits a false replay. The conditional search adds the fifth law to close that gap.

The optional history pass verifies the signatures, gate binary, decisions, rows and totals using the existing verifier. It checks that each receipt's theorem metadata matches the baseline. Use `--roots` to supply a separately trusted root. The sample defaults to the replay directory's public key. The report preserves the original decision and computes a projection on each recorded input. This comparison leaves recorded history intact and holds each input ledger fixed.

In the 20 synthetic receipts, the closest alternative changes two retries, request `A` at sequence 3 in the retry race and request `rest` at sequence 5 in the boundary run. Each fixture database has its own sequence. The gate that always replays instead of refusing changes six other decisions, including the 41-unit request `too-much` at sequence 2. It reports a replay even though it adds nothing to the ledger.

## Inspect another Lean dependency graph

After `lake build +AssuranceLean.Dependencies`, use an inspection file with the following imports and command.

```lean
import AssuranceLean.Dependencies
import AssuranceRuntime.RefundRequirement

#assurance_dependencies [LanguageWalkthrough.RefundLimitV1,
  AssuranceRuntime.Refunds.refund_history_within]
  within [LanguageWalkthrough, AssuranceRuntime.Refunds, AssuranceRuntime.LLMContracts.Spending]
```

Capture its JSON output from `lake env lean Inspect.lean` for each built revision. Use the same roots, namespaces and pinned toolchain. Run `python -B requirement_impact.py before.json after.json --output impact.json`. Supply `--root` repeatedly to restrict the reported paths.

The extractor follows constants in elaborated types and bodies inside the specified namespaces. It records references beyond those namespaces as boundary names. The comparison hashes Lean's printed expression representations with SHA-256 and traces a shortest dependency path in each version separately. For example, `refund_history_within` depends on `post`, which uses `decideRefund`. A reachable edit identifies a reason to recheck the claim. The behavioral search determines whether a tested outcome changes. These fingerprints are sensitive to representation changes, and external libraries, host code and operational assumptions need separate version tracking.
