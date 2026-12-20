# Which changes matter to a refund decision?

The refund gate can book a new request, replay an exact retry or refuse a request. The three receipt theorems constrain booking, the cap across histories and over-budget competitors. They leave room for three alternative gates, including one that calls every refusal a replay. AssuranceLean generates these alternatives from the original gate.

## Run the comparison

From `project/`, use the pinned Lean toolchain and the Python environment described in [the receipt guide](RECEIPTS.md). Choose fresh output paths.

```sh
python -B ../examples/partial-refunds/validate.py --receipts ../validation/retry-inputs
python -B runtime/refund_adequacy.py --receipts ../validation/retry-inputs --output ../validation/retry-impact.json --emit-dir ../validation/retry-modules
```

Omit `--receipts` to run only the proof comparison and search. The report includes each generated source. The optional `--emit-dir` also saves each as `alternative-N/Refunds.lean`. Replace that option with `--candidate path/to/Refunds.lean` to supply a single implementation. Use `--candidate AssuranceRuntime/Refunds.lean` as an unchanged control. All builds use temporary directories under the same Lean declaration names. The live gate continues to supply the baseline for signed receipt verification.

## What the generator searches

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

The [additional retry law](Tests/RefundRetryLaw.lean) requires that repeating an immediately booked request returns replay for every capture, ledger and request. Lean proves that law for the original gate and checks the outcome of every such retry for each generated gate (`provedBookedRetryOutcome`). For the selected gate Lean also proves the negation of the law using the concrete witness. The fourth law still permits a false replay. A further requirement could say that replay is allowed only if a matching request already exists in the ledger.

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
