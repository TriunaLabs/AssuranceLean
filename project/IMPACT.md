# Which changes matter to a refund decision?

The refund gate makes three decisions. A new refund can book, an exact retry can replay, and a request can be refused. The original three receipt theorems constrain booking, the cap across histories and over-budget competitors. A gate that refuses every retry can satisfy all three.

## Run the comparison

From `project/`, use the pinned Lean toolchain and the Python environment described in [the receipt guide](RECEIPTS.md). Choose fresh output paths.

```sh
python -B ../examples/partial-refunds/validate.py --receipts ../validation/retry-inputs
python -B runtime/refund_adequacy.py --receipts ../validation/retry-inputs --output ../validation/retry-impact.json
```

Omit `--receipts` to run only the proof comparison and search. Pass `--candidate path/to/Refunds.lean` to check another implementation with the same declarations. For a control, supply `AssuranceRuntime/Refunds.lean` itself. The default candidate is a test mutation that preserves the booking predicate and changes retry handling. Both sources compile in temporary directories under the same Lean declaration names. The live gate continues to supply the baseline for signed receipt verification.

The report contains the source and declaration hashes for both versions. Lean checks each refund module and requirement module with `leanchecker`. The comparison requires the same three receipt theorem types, approved axiom inventories, requirement identity and requirement proof type. A change to the shared specification definitions stops the experiment. A changed proof body is recorded separately. The candidate may change `decideRefund` and introduce helpers. The tool compares Lean definitions. The historical gate binary has its own hash check.

## Read the counterexample

The default search starts empty and tries all one- and two-request histories for IDs A and B, with captured amounts and request units from zero through two. Each implementation computes its own ledger by applying `post`. The tool compares the decision and the totals before and after the final request. It searches shorter histories first and sends the first distinguishing input back to Lean for independent proofs by reduction.

| Capture | First request | Second request | Original | Candidate | Final totals |
| --- | --- | --- | --- | --- | --- |
| 1 | A, 1 unit | A, 1 unit | replay | refuse | 1 and 1 |

Six of the 126 cases distinguish the gates. `adequacy.disagreements` lists them. `--bound` changes the inclusive amount limit. `noWitnessWithinBound` means the selected observations agreed throughout the finite search. Proving equivalence for every history would require a separate theorem.

The [additional retry law](Tests/RefundRetryLaw.lean) requires that repeating an immediately booked request returns replay for every capture, ledger and request. Lean proves that law for the original gate. For the discovered retry witness it also proves the negation of the law for the mutation. The fourth law is evaluated separately so the test can measure what the original three allow.

The optional history pass verifies the signatures, gate binary, decisions, rows and totals using the existing verifier. It checks that each receipt's theorem metadata matches the baseline. Use `--roots` to supply a separately trusted root. The sample defaults to the replay directory's public key. The report preserves the original decision and computes a projection on each recorded input. The 20 synthetic receipts include two changed retries, request A at sequence 3 in the retry race and request rest at sequence 5 in the boundary run. Each fixture database has its own sequence. This comparison leaves recorded history intact and holds each input ledger fixed.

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
