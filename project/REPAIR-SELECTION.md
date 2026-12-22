# Which minimum repair should we use?

The [requirement evolution study](REQUIREMENT-EVOLUTION.md) makes the stress case reachable and checks all previously verified programs against the expanded contract.

The selector recommends one exact SQL pair or event policy for every source in the [minimum repair catalog](UNIVERSAL-REPAIRS.md). Lean checks that the selected implementation satisfies the review contract for every finite serialized history in the model. It also checks minimum edit cost and the ranking of every equally cheap correct alternative. The output is a recommendation for the synthetic stores. The replay leaves the source implementations intact.

| Domain | SQL ties resolved | Event policy ties resolved | Only one minimum repair | Already correct |
| --- | ---: | ---: | ---: | ---: |
| Research | 49 | 6 | 69 | 23 |
| Prior commercial use | 49 | 6 | 69 | 23 |

Both domains use the same policy. Each domain has 147 catalog entries, including 124 defective implementations. The separate ceiling control still selects removal of the revision limit.

## Two decisions

**Research SQL trial 52.** A stale ticket could succeed, and a second reviewer could overwrite the receipt. Eight two-edit repairs meet the contract. The selector checks revision equality in the join and preserves the first receipt on conflict. The next best option checks equality in a filter. Their risk, dependencies and estimated work are identical. The selected version keeps the relationship between the two tables in the join and needs one fewer filter.

**Prior commercial use event policy 28.** Both three-edit repairs replace a revision-zero restriction with a stale-ticket veto and reopen the review during publication. One vetoes a commit in the approved phase. The other vetoes a commit whenever a receipt exists. The selector chooses the receipt check. It still protects the original receipt if a future workflow allows pending reviews to retain receipts.

| Source | Candidate | Duplicate risk | New dependencies | Guard work | Complexity |
| --- | --- | ---: | ---: | ---: | ---: |
| SQL 52 | **Join + preserve** | 0 | 1 | 6 | 0 |
| SQL 52 | Filter + preserve | 0 | 1 | 6 | 1 |
| Event 28 | **Receipt + immediate reopening + freshness** | 0 | 1 | 6 | 2 |
| Event 28 | Approved phase + immediate reopening + freshness | 1 | 1 | 6 | 2 |

## Ranking policy

The selector starts with all verified minimum edit sets. It takes the lower penalty at the first difference in this list. Original synthesis order resolves an exact tie.

1. **Duplicate receipt risk.** Would a fresh revision-one ticket succeed in the pending phase with an existing receipt? A second write costs one point. This hypothetical state is unreachable under the current contract.
2. **Added guard dependencies.** Count newly consulted categories among revision, phase and receipt. SQL's existing uniqueness constraint can preserve a conflicting receipt without a new read predicate.
3. **Modeled guard work.** Count tests until the first veto in expression order across fresh, stale, approved-with-receipt and reopened-with-stale-ticket inputs. An explicit SQL receipt subquery costs two units. Other tests cost one, including SQL conflict handling when reached. This estimate does not measure latency or SQLite's optimizer.
4. **Structural complexity.** Count SQL filter predicates and conflict-update assignments, or event vetoes. This maintainability proxy favors putting equality between joined columns in the join.

Across the 55 ties per domain, the first difference from the runner-up was duplicate risk in six cases, dependency count in 12, guard work in 25 and complexity in 12. The ranking is a configurable design choice in the [scoring code](Tests/RepairSelection.lean). Lean verifies its application. These penalties do not establish a universal engineering preference.

## Where a new requirement would matter

In each domain, 21 tied sources had a choice between accepting and rejecting a duplicate in the stress case. All 21 selected a rejecting repair. Nine tied SQL sources had no rejecting minimum option. Their IDs are 32, 35, 38, 54, 63, 69, 80, 83 and 108.

Across the entire selection, including single options and unchanged entries, 15 of 49 distinct selected targets admit the stress-case duplicate. The report flags every affected source. If a future workflow makes this state reachable, add the requirement and repeat synthesis before reusing those targets.

## Verification and reproduction

[The generic theorem](AssuranceLean/RepairSelection.lean) uses the minimum proof's completeness guarantee to compare against every equally cheap correct edit set in the menu. [The generator](selection_proofs.py) records scores and the exact target. Lean recomputes them, checks the submitted choice and derives its correctness from the earlier universal proof. Negative controls cover a correct but disfavored alternative, a nonwinner, altered target and missing scores.

[Runtime checks](runtime/test_repair_selection.py) exercise the stress input for all 64 distinct minimum targets and rerun the six earlier histories on the 49 distinct selected programs in each domain. These executions supplement the proof. The model assumes atomic serialized transactions, the specified evidence mapping and Boolean credential validity. Database internals, external authenticity and legal conclusions remain outside the proof.

Run from the project directory with the pinned toolchain, runtime dependencies and an unused output directory.

```sh
python -B validate_stategraph.py ../validation/selection-run
```

Open `repair-selection/report.md` for the per-source decisions. `selection.json` contains every score and the selected program. Target IDs index the corresponding profile's program catalog in `universal-repairs/`. The same directory as the report contains `observations.json`, `SelectionReplay.lean` and `validation.json`. The GitHub replay artifact places these files under `stategraph/repair-selection/`.
