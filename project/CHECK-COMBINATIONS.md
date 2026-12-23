# Which checks can fail together?

For both research and prior commercial use, the [previous study](REQUIREMENT-GENERATION.md) proved that each reinforced program could lose any one original check. This study removes simultaneous combinations of checks, including the backups themselves. It also repeats the search on the original programs to separate the effect of reinforcement.

**Every reinforced program tolerates any single omission. Each has three pairs that can change an approval.** One pair protects the revision, one protects the pending phase and one protects the receipt. Losing one check from each of three different pairs still leaves all three conditions protected.

## An example that single omissions miss

SQL targets 33, 73, 75, 108, 116, 118 and 119 already protect the original receipt in two places. The insert checks that there is no previous receipt (`whereUnspent`). On a uniqueness conflict it also leaves the existing receipt alone (`preserve`).

| Omitted checks | Result when Bob commits after reconsideration |
| --- | --- |
| Neither | Refuse and keep Alice's receipt |
| Only the absence check | Conflict handling preserves Alice's receipt |
| Only conflict protection | The absence check prevents the write |
| Both | Approve and replace Alice's receipt with Bob's |

The earlier receipt remains valid when a supported approval returns to pending. The failing history is Alice reads → Alice commits → reconsider → Bob reads → Bob commits. The minimum repair restores either missing check. Both choices work for every modeled history.

The same search also finds stale approvals after republication and approvals of reopened reviews after withdrawal. Research withdraws the independent count for a cohort run. Prior commercial use withdraws the matching observation of a build effect. Both use synthetic evidence.

## Exhaustive results

A case is one target and one subset of missing locations, including the empty set. A **minimal failure** means the case fails and every proper subset passes. Losing extra checks can preserve a failure, so the total failure count includes many supersets. The counts below are per domain.

| Domain | Version | Targets | Cases | Failures | Minimal singles | Minimal pairs |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Research | Original | 62 | 848 | 733 | 179 | 7 |
| Research | Reinforced | 62 | 6,208 | 3,589 | 0 | 186 |
| Prior commercial use | Original | 62 | 848 | 733 | 179 | 7 |
| Prior commercial use | Reinforced | 62 | 6,208 | 3,589 | 0 | 186 |

Of the 466 two-check omissions in each reinforced catalog, 186 fail and 280 pass. The failing pairs comprise 179 original checks paired with their added backups and seven pairs of pre-existing receipt checks. No minimal failure requires three or more omissions. The larger search space after reinforcement includes the additional backup locations, so raw failure counts across versions measure different cases.

## Minimum repairs

One edit restores one missing location. A repair must preserve correct approvals as well as refuse invalid ones. For each reinforced target the missing checks can leave zero, one, two or three conditions unprotected.

| Unprotected conditions | Cases per domain | Minimum restores | Equally small choices per case |
| ---: | ---: | ---: | ---: |
| 0 | 2,619 | 0 | 1 |
| 1 | 2,619 | 1 | 2 |
| 2 | 873 | 2 | 4 |
| 3 | 97 | 3 | 8 |

For example, if target 0 loses its revision comparison, its pending predicate and both corresponding backups, restore either revision check and either pending check. All four two-edit choices work.

## How to check the result

- [The runtime search](runtime/test_check_combinations.py) enumerates the powerset of the locations in each program. It runs each distinct configuration on SQLite and the event store, caches identical configurations and finds every minimum restoration by looking up the already executed smaller omissions. It runs 11,680 histories per domain.
- [The review proof](Tests/CheckCombinations.lean) connects the remaining checks to the SQL and event votes, replays distinguishing histories for each condition, and proves that a commit decision is correct exactly when each required condition still has a working check. The proof applies after every finite modeled history with a held ticket and matching credential.
- [The generic proof](AssuranceLean/CheckCombinations.lean) characterizes minimal failures and proves the lower bound on repair cost. [The replay](combination_proofs.py) binds the minimal pairs to the previous verified catalogs. It compares every observed failure, cost and set of tied repairs with Lean's enumeration.

The model treats a missing location as disabled throughout the experiment. It assumes serialized transactions and the existing evidence and credential model. The proof covers the supported SQL fragment and veto policies. It does not certify a database engine, deployed code, real evidence or legal conclusions.

From the project directory, use a fresh output directory with the pinned toolchain and runtime dependencies.

```sh
python -B validate_stategraph.py ../validation/combination-run
```

Open `check-combinations/report.md` for the exact target IDs and pairs. In each domain JSON file, `programs` contains the original and reinforced versions, `cuts` lists minimal failures and their witnesses, and `cases` gives every omission and all minimum restorations. `CombinationReplay.lean` and `validation.json` provide the checked statements and evidence hashes. GitHub retains these under `stategraph/check-combinations/`.
