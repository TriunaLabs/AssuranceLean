# Does this exhibit support the assigned requirement?

A dossier can be complete and still describe two different transactions. A study can reproduce
a reported percentage using observations from the wrong cohort. The [compiled gate](ContextGate.lean)
now checks each structured statement against one reviewed target before returning `ready`.

[Lean correspondence rules](AssuranceLean/Correspondence.lean) · [Independent fixtures](runtime/test_correspondence.py) · [Replay results](../evidence/correspondence.json)

## Read the decision

| Input | Completeness | Correspondence | Explanation |
| --- | --- | --- | --- |
| Six supported research records, patient result for another cohort | Pass | Fail | `mismatched` identifies `patient-result` |
| Study lists 1 of 4 and the calculation uses 2 of 8 | Pass | Fail | `countsMatch` is false even though both calculate 25% |
| Seven supported prior-use records, observation for another transaction | Pass | Fail | `mismatched` identifies `observation` |
| Permitted cutoff, execution outside the asserted period | Pass | Fail | `targetValid` is false |
| Matching records and current review conditions | Pass | Pass | Eligible for technical review only. The host still returns `action = hold` |

`missing` identifies absent or unsupported roles. `mismatched` lists supplied roles whose
content disagrees with the target. An empty list by itself cannot establish readiness.
The [completeness check](COMPLETENESS.md) still enforces role and digest uniqueness.
The policy, conflict, chronology, arithmetic and review conditions also remain in force.

## What is compared

The host reads the exact admitted bytes as a canonical JSON object using the existing bounded parser.
It rejects duplicate keys, noncanonical encodings and unsupported numbers. Every statement contains
its own role and subject. Lean constructs the expected statement from the reviewed target, compares
the normalized JSON representation and rejects missing or additional attributes.
The role names come from Lean. The caller cannot select a different matching rule.

| Research role | Fields bound to the study |
| --- | --- |
| population | Run, cohort and denominator |
| method | Run, method and percent unit |
| patient-result | Run, cohort, method, event count and denominator |
| mapping | Citation, normalized work, revision, source digest and locator |
| coverage | Run and cohort with observed coverage equal to the denominator |
| review | Citation, policy revision and positive review |

| Prior-use role | Fields bound to the claim |
| --- | --- |
| requirements | Operation and ordered limitations including parent limitations |
| source | Operation and source digest |
| build | Source and build digests |
| deployment | Build, site and configuration |
| execution | Operation, site, configuration, build, transaction, tick and effect |
| transaction | Commercial flag, operation, transaction and tick |
| observation | Operation, site, build, transaction, tick, effect and observer |

The two profiles use explicit, narrow schemas. A research submission now requires run and method
on the reviewed row. Use `prior_scope(target, parent, child, period, cutoff)` and pass `target`
to the dossier adapter. The new prior-use scope binds the entire target. Reissue admissions from
reviewed exhibits when upgrading. Old opaque bodies and metadata-only witnesses no longer suffice.

[Study](AssuranceLean/EvidenceProfiles.lean) and [prior-use](AssuranceLean/Profiles.lean)
theorems require a matching witness for **every** required role on an accepted submission.
The generic rejection theorem also shows that any mismatched witness in the submitted list
blocks agreement and appears in the mismatch list. The study proof ties the actual calculation
counts to the target. The [kernel audit](Tests/ContextControls.lean) covers these theorems.

## Reproduce

From project/ with the pinned runtime environment, choose a fresh output directory.

```sh
lake build context_check
lake env lean Tests/ContextControls.lean
python -B runtime/test_correspondence.py ../validation/correspondence.json
```

The fixture mutates one field at a time and adds absent-field and extra-field cases for each role.
The harness deliberately grants new synthetic admissions to adverse inputs. All 102 packets are
complete. Lean must still reject them. The full [paired replay](../CONTROLS.md) includes the
existing absence, stale support and substitution controls.

The host supplies trusted targets, authorization and byte-to-digest binding. Raw Lean input alone
does not authenticate a file. Exact correspondence within this schema cannot establish the truth
of a statement, the independence of an observer, real execution, scientific replication or a legal
conclusion. Different observer and subject identifiers provide only a modeled identity check.
