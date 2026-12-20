# Which changes matter to a refund decision?

**The seventh requirement rules out zero-unit replays on any ledger.** Two generated gates still disagree with the original when supplied rows give different amounts for the same identifier. This state cannot arise through the modeled booking process.

## Seven requirements and conflicting ledger entries

The [seventh law](Tests/RefundRetryLaw.lean), `refuses_zero_units`, requires refusal for every zero-unit request, for any capture and ledger. The original gate already behaved this way. Lean refutes the law for each of the three six-law alternatives using its earlier witness.

Consider a capture of three units with two supplied rows, newest first. They record A for two units and A for one unit. Now request A for one unit.

| Gate | Decision | Reason |
| --- | --- | --- |
| Original | Refuse | The first row with ID A has a different amount. |
| Generated gate 1 | Replay | The request is for one unit and an exact entry exists. |
| Generated gate 2 | Replay | The request is positive and an exact entry exists. |

All three leave the total at three. The fifth law permits a replay because there is a matching entry. The sixth protects an actual booking across later requests. It cannot force a decision between conflicting supplied rows. The [signed receipt verifier](runtime/verify_receipt.py) rejects duplicate identifiers before replaying the gate.

Run the seven-law search from `project/` with the pinned toolchain and [receipt environment](RECEIPTS.md). Choose fresh output paths.

```sh
python -B ../examples/partial-refunds/validate.py --receipts ../validation/seven-inputs
python -B runtime/refund_adequacy.py --reject-zero --receipts ../validation/seven-inputs --output ../validation/refund-seven.json --emit-dir ../validation/seven-candidates
```

The search tries changing one decision value under zero, one or two conditions. It adds exact entry membership and zero units to the three earlier tests. Of 306 proposals, 202 fail a necessary condition on the probes and 102 have no new observed behavior. The two remaining gates each carry all seven proofs. Lean also checks the concrete disagreement for each. The report retains the three signed theorem records and lists the four additional proofs under `replayLaws`.

| Default inputs | Gate 1 differences | Gate 2 differences |
| --- | ---: | ---: |
| 2,336 histories starting empty | 0 | 0 |
| 160 single-row inputs | 0 | 0 |
| 640 two-row inputs | 8 | 16 |
| 20 signed receipts | 0 | 0 |

The supplied cases enumerate IDs A and B, amounts and captures from zero through three, and rows whose total fits the capture. The search tries positive rows first to isolate the ID conflict. With `--bound 2`, separate three-request controls at capture three screen out proposals that would fail persistence beyond that bound.

The [Lean proof](Tests/RefundRetryLaw.lean) `valid_ledger_reachable` reconstructs any newest-first list of refund requests with positive amounts, unique identifiers and a total within the capture. Booking the rows in reverse order from empty produces the exact ledger. Together with `determined_from_empty`, this proves agreement for **every** such ledger under the modeled commit rule, regardless of search bounds.

## Six requirements and the boundary of the guarantee

Once a request books, an exact retry must replay after **any finite sequence of later requests** on the same capture. That includes refusals, retries and other successful bookings. Lean proves this in [`acknowledges_later_retry`](Tests/RefundRetryLaw.lean).

The same file proves `determined_from_empty` for an arbitrary implementation. The first law fixes which requests book. With the same update rule, the two ledgers therefore evolve identically. The fifth law allows replay only for an exact entry, and the sixth requires replay for every entry booked along that history. Refusal is the only remaining decision. This argument covers every finite history, independent of the generator's bounds. It assumes a fixed capture, an empty starting ledger and the modeled rule that only bookings add entries. It says nothing about a different writer, storage failures or provider behavior.

Run the six-law search from `project/` with the pinned toolchain and [receipt environment](RECEIPTS.md). Choose fresh output paths.

```sh
python -B ../examples/partial-refunds/validate.py --receipts ../validation/six-inputs
python -B runtime/refund_adequacy.py --persistent --receipts ../validation/six-inputs --output ../validation/refund-six.json --emit-dir ../validation/six-candidates
```

| Inputs | What the search found |
| --- | --- |
| 2,336 histories starting empty | 86 of 114 proposals failed a necessary condition, including all five earlier alternatives. The remaining 28 agreed on the probes. |
| 160 supplied ledgers | Three implementations passed all six proofs and disagreed on 8, 2 and 6 inputs respectively. |
| 20 signed receipts | All three implementations reproduced every recorded decision. |

For the supplied inputs, the search tries one existing row with an amount from zero through the capture, then a request. It uses IDs A and B, and captures and request amounts from zero through three. Every disagreement involves a zero-unit row and an identical zero-unit request. The original refuses. A generated gate replays whenever the newest row matches, or only when that match coincides with a full or non-full capture. A zero-unit row cannot be booked, so the sixth law never requires replay for it. The fifth law permits replay because the row exists. The [receipt verifier](runtime/verify_receipt.py) rejects a zero-unit committed row.

The report separates `synthesis.fromEmpty` from the combined search. Each candidate's `adequacy` lists counts under `fromEmpty` and `suppliedLedger`. The top-level counterexample concerns a supplied ledger. The report preserves the original three signed theorem records and checks the other three laws separately.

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

The fourth law applies to the state immediately after A books. The fifth rules out acknowledgements without a matching row. The sixth requires the gate to acknowledge A after B books.

## Reproduce the five-law comparison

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
