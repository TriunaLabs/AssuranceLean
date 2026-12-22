# Which review implementations satisfy the requirements?

The [universal repair study](UNIVERSAL-REPAIRS.md) synthesizes all least-cost corrections in a declared edit menu and proves their correctness.

Lean proves the original review store satisfies the contract for every finite serialized history in the model. It also identifies implementations that agree with each other and still violate the same requirement.

| Profile | SQL proved | SQL refuted | Event policies proved | Event policies refuted |
| --- | ---: | ---: | ---: | ---: |
| Research | 19 | 94 | 4 | 30 |
| Prior commercial use | 19 | 94 | 4 | 30 |

Each profile has 113 SQL statement pairs and 34 distinct event policies. Several SQL variants correspond to the same policy. Each direction of the [transfer catalog](UNIVERSAL-TRANSFER.md) is checked. A second proof checks each event policy on its own profile's inputs. The extra revision ceiling is a separate control.

## What failed?

The search reports one counterexample per failed implementation. A variant can violate multiple rules. Counts below are per profile.

| First reported violation | SQL | Event policies | Example of a distinguishing history |
| --- | ---: | ---: | --- |
| Delayed reopening | 54 | 18 | Withdraw the second record. A pending review stays pending. |
| Stale commit | 22 | 6 | Alice reads. A publication advances the revision. Her old copy still wins. |
| Refusal of a valid commit | 14 | 5 | Republish unchanged evidence. Alice reads the new revision and gets refused. |
| Receipt overwritten | 4 | 1 | Alice and Bob read. Alice commits. Bob replaces her receipt. |

**A concrete failure in both domains.** Research uses a cohort manifest and independent count joined by run. Prior commercial use uses an operation and an observed build effect joined by transaction. When the second record is withdrawn, the review must immediately reopen. An implementation that waits for a notification fails after that one call, even if the next notification would repair the state.

**Which side was right at revision 3?** The extra SQL guard `c.current<=2` passed the 42 probes and disagreed with the event policy on the fifth call. The contract requires a successful commit after three unchanged publications and a fresh read. Lean refutes that SQL guard and proves the uncapped event policy correct.

## Contract and proof

The [requirements machine](Tests/RequirementCorrectness.lean) specifies the reply and full state after each call. It reads raw records to require both expected values, matching keys and time in [16, 20). It independently checks the meaning of the implementation's support predicate.

- A read issues a reviewer-specific copy only for a pending, supported review. A new read replaces that reviewer's copy.
- An authenticated commit consumes a matching copy. Approval requires a fresh revision, pending phase, current support and no receipt. Every such approval must succeed. A bad credential or missing copy leaves the state unchanged.
- A successful publication advances the revision even if the data is unchanged. Stale writers and backward clock moves are rejected. Loss of support reopens the review immediately, preserving any earlier receipt. A notification consults the current evidence.

The [generic checker](AssuranceLean/RequirementCorrectness.lean) lifts agreement on reachable steps to all finite histories. The proof maintains three facts. Pending reviews have no receipt. Approved reviews have a receipt and support. Held tickets never come from the future, and a current ticket implies supported evidence and a phase other than reopened. These facts explain why some different guards are correct even though they disagree on impossible combinations of state.

The [search](runtime/test_requirement_correctness.py) explores short histories breadth first on synthetic event stores and reruns each failing history on every linked SQL variant. It uses one read and commit per reviewer and at most one publication for the original catalog. The ceiling control allows three publications. The host supplies proposed observations. Lean checks the operations, replies, phases, receipt identity and reason for each failure. Any candidate without a witness must pass the inductive proof. Missing proof coverage stops validation.

## Scope and reproduction

The proof covers arbitrary starting snapshots in a pending review at revision zero, arbitrary reviewer IDs and every finite sequence of modeled calls. It assumes atomic serialization, natural-number clocks and revisions, and a Boolean token-validity input. It does not verify SQLite or Python internals, crash recovery, fairness, real evidence authenticity, scientific truth or legal entitlement.

From the project directory with the pinned toolchain and runtime dependencies, choose an unused output directory.

```sh
python -B validate_stategraph.py ../validation/requirements-run
```

Open `requirements/report.md` for trial IDs, `requirements/search.json` for executed histories and `requirements/RequirementReplay.lean` for the checked classifications. The GitHub evidence artifact places them under `stategraph/requirements/`. In the search file, each key names the receiving event profile. The `source` field names the SQL profile. A null entry is a proof obligation. Only the checked result authorizes reporting it as proved.
