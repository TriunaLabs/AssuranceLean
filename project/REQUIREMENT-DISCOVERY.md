# Which possible requirement changes would invalidate verified reviews?

The [next study](REQUIREMENT-GENERATION.md) derives new requirements from the individual checks in these repaired programs and the existing approval rule.

A reviewer may want to inspect a case after it leaves the pending phase. What happens if the new inspection feature issues a normal revision-bound ticket? The approval rule stays the same. Only a supported, pending review without a receipt may approve.

The [previous study](REQUIREMENT-EVOLUTION.md) started with a specific requirement change. Here the input is a family of changes. The search explores reachable review states and proposes one inspection permission for each distinct combination of phase, evidence support and receipt presence outside pending. It tests the old commit programs with those tickets and searches for edits when an approval violates the contract.

## Which changes break the contract?

| Phase at inspection | Evidence supported | Receipt exists | Research failures | Prior commercial use failures |
| --- | --- | --- | ---: | ---: |
| Reopened | No | No | 38 | 38 |
| Approved | Yes | Yes | 0 | 0 |
| Reopened | Yes | No | 38 | 38 |
| Reopened | No | Yes | 0 | 0 |
| Reopened | Yes | Yes | 0 | 0 |

Both breaking permissions affect the **same 38 of 70 programs** in each domain. Enabling either one is enough. The other three are safe even in combination. Of the 31 nonempty combinations, 24 break those programs and seven preserve all 70. The empty baseline also passes.

The catalog contains every distinct minimum target from the previous migration, including unselected alternatives. Of 54 distinct previously selected targets, 32 fail. They account for 36 earlier source decisions because several shared a target. Counts are per domain.

## Two failure traces

| Step | Research | Prior commercial use |
| --- | --- | --- |
| Withdraw | Remove the independent count for the cohort run | Remove the observed build effect for the transaction |
| Optionally restore | Restore the matching count | Restore the matching effect |
| Inspect | Bob obtains a current ticket for the reopened review | Bob obtains a current ticket for the reopened review |
| Attempt approval | A defective program approves and writes a receipt | A defective program approves and writes a receipt |

Without restoration, the approval lacks supporting evidence. With restoration, the evidence matches again but the review is still reopened. The program must refuse both attempts and leave the receipt absent. The old verification remains valid under its original permissions. Previously a reopened review could never issue this current ticket.

## What changes in the implementation?

| Family | Affected target IDs in each evolution catalog | One minimum edit |
| --- | --- | --- |
| SQL | 5, 8, 9, 16, 17, 20, 21, 23, 24, 26, 38, 39, 42, 43, 50, 51, 54, 55, 56, 57, 60, 61, 70, 71, 78, 79, 82, 83, 84, 86, 92, 93 | Add `AND c.phase='pending'` to the receipt insertion |
| Event policy | 98, 99, 100, 101, 107, 109 | Add the `reopened` veto |

[The search](runtime/test_requirement_discovery.py) runs the SQLite and event implementations on synthetic evidence. It generates one-edit candidates from missing SQL predicates and other available SQL edits, or absent event vetoes. It tries each candidate against all five contexts. The inspection adapters live in the benchmark. Running the study leaves existing applications and permissions unchanged.

## What Lean verifies

- [The replay](discovery_proofs.py) binds the sources and prior selections to the checked evolution catalog. Lean checks the old universal contract again, matches the rendered replacement programs, and replays the required and observed outputs for each reported failure.
- [The review proof](Tests/RequirementDiscovery.lean) checks all finite serialized histories of the model. Previously verified calls are still available, including reconsideration. An inspection is authorized by its specific grant. A history that needs only one grant remains a counterexample under any larger set containing it.
- [The general theorem](AssuranceLean/RequirementDiscovery.lean) combines those failures with a proof that arbitrary mixtures of the remaining permissions are safe. For any requested set, the selected repair costs zero when the program still works. Otherwise the counterexample rules out zero edits and a verified one-edit implementation suffices, even when both changes apply. This establishes minimum cardinality within the edit model. It makes no uniqueness claim.

Discovery is limited to the inspection permissions described above. The host explores a finite abstraction for proposals. The safety proof has no history-length cutoff. It assumes atomic serialization, the modeled evidence rules and credential validity. It does not establish external evidence authenticity, legal conclusions, or correctness of the database engine.

## Replay and inspect

Run the following from the project directory with the pinned toolchain and runtime dependencies, using a fresh directory.

```sh
python -B validate_stategraph.py ../validation/inspection-run
```

Under `requirement-discovery/`, open `report.md` for the affected source and target IDs, `migration.json` for the exact conditional replacements, and the two domain JSON files for the probes, candidate edits and permission combinations. `DiscoveryReplay.lean` contains the generated certificates and `validation.json` links their hashes to the previous replay. The GitHub evidence artifact places the same files under `stategraph/requirement-discovery/`.
