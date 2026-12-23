# Which existing checks does a verified approval depend on?

The [next study](CHECK-COMBINATIONS.md) removes combinations of checks, including the backups introduced here, and verifies every minimum restoration.

Suppose a refactor loses one condition in a receipt query, or an event policy stops checking one veto. Which approvals could change? Which checks already have a second line of defense?

This study starts with the [verified inspection targets](REQUIREMENT-DISCOVERY.md) and the existing [approval rule](Tests/RequirementCorrectness.lean). It generates a stronger requirement for each relevant implementation check. **If that check is omitted, every commit with a held ticket and matching credential must still give the decision required by the original contract.**

The new requirements are proposals. The original proofs and policies stay in force. In particular, a failure here does not mean the intact program failed its original contract.

## How the proposals arise

1. [Lean](Tests/RequirementGeneration.lean) reads the previously verified SQL syntax trees and event policies. It extracts revision comparisons, phase and receipt predicates, conflict handling and event vetoes. The 70 previous programs converge on 62 distinct repaired targets per domain.
2. [The generator](AssuranceLean/RequirementGeneration.lean) changes one input at a time from an eligible approval. It evaluates the existing `permitted` rule and each extracted check. A site qualifies when both accept the starting case and reject a common variation. These contrasts identify dependencies. Only reachable histories can establish a failure.
3. [The runtime](runtime/test_requirement_generation.py) omits one original check on synthetic stores and compares the resulting commits with the intact program. It searches subsets of three secondary checks and replays both the individual repairs and the combined set.
4. [The generated proof](generation_proofs.py) binds the programs to the prior catalog. Lean recomputes the site list, checks each witness against the contract, and verifies the necessary and sufficient edits for every subset of the proposed requirements.

For example, SQL target 0 checks revision in the join and protects the receipt with `DO NOTHING`. Target 1 uses an explicit absence check for the receipt. Target 33 has both receipt checks. The generator produces different obligations for all three. Removing either receipt check alone leaves target 33 protected.

The generator is limited to the modeled commit checks and the single-omission change operator. Withdrawing a record changes the contract's decision. The stores have no direct evidence-support predicate in their commit guards, so it generates no separate omission for that input. The proof uses the earlier ticket and phase invariants to account for support.

## Results per domain

| Result | Research | Prior commercial use |
| --- | ---: | ---: |
| Distinct targets | 62 | 62 |
| Generated program and check pairs | 228 | 228 |
| Already satisfied | 49 | 49 |
| Fail with a checked counterexample | 179 | 179 |
| Minimum individual repair costs one check | 179 | 179 |
| Minimum combined repair costs two checks | 7 | 7 |
| Minimum combined repair costs three checks | 55 | 55 |

These are 228 applications of ten check types in each domain. The 62 intact controls are excluded. Of the 49 passing changes, 35 remove a redundant exclusion of approved cases and 14 remove one of two receipt protections.

### Three ways to obtain an incorrect approval

| Omitted protection | Failing history | Failures per domain |
| --- | --- | ---: |
| Current revision | Bob reads, the same evidence is republished, Bob commits the stale copy | 62 |
| Pending phase | Evidence is withdrawn, Bob inspects the reopened review and commits | 62 |
| Existing receipt | Alice reads and commits, the review returns to pending, Bob reads and commits over Alice's receipt | 55 |

For research, withdrawal removes the independent count for the cohort run. For prior commercial use, it removes the matching observation of the build effect for the transaction. Both profiles use synthetic evidence.

## What minimum means

One edit adds one predicate to a secondary check inside the same transaction. The SQL adapter adds conditions in a separate `EXISTS` clause. The event adapter checks the proposed vote before allowing the write. The model keeps these backups available when one original check is omitted. It assumes no simultaneous loss of multiple checks or their underlying data.

Each failure witness passes every other backup and is refused by the necessary one. This rules out every patch omitting that backup. Lean proves that the selected checks together suffice for every finite modeled history, including all inspection permissions and reconsideration, and that no smaller set works in the three-predicate menu. IDs 33, 73, 75, 108, 116, 118 and 119 already have redundant receipt checks, so they need only two backups.

The theorem concerns commit decisions after arbitrary modeled histories. It connects the vote to the SQL and event interpreters. SQLite execution and the Python adapters are separately replayed. The result assumes serialized transactions and the existing credential model. It makes no claims about deployed code, real evidence authenticity or legal conclusions.

## Reproduce

From the project directory, use the pinned toolchain and runtime dependencies with a new output directory.

```sh
python -B validate_stategraph.py ../validation/generation-run
```

In `requirement-generation/`, open `requirements.json` for the Lean-generated proposals, `report.md` for the affected targets, and `migration.json` for the combined replacement programs. The domain JSON files contain each witness and individual repair. `GenerateChanges.lean` includes sensitivity controls, `GenerationReplay.lean` checks the results, and `validation.json` links the evidence hashes to the previous replay. GitHub retains these files under `stategraph/requirement-generation/`.
