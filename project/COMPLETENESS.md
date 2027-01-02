# Evidence completeness for research and prior commercial use

The [correspondence checks](CORRESPONDENCE.md) also compare the content of each admitted exhibit
with its assigned role. An otherwise complete packet can still fail that comparison.

A correct calculation can lack the evidence needed to support a research assertion. A record of
execution can lack the rest of a prior-use dossier. In both situations the reviewer should see
what is missing and the decision must stay on hold.

The [Lean contract](AssuranceLean/Completeness.lean) fixes the requirements in the checker.
Neither the submitter nor the Python adapter chooses the expected length or the required categories.
The [recorded results](../evidence/completeness.json) are reproduced by CI.

| Profile | Required categories | Example that stays on hold |
| --- | --- | --- |
| Research, direct result | population, method, patient-result, mapping, coverage, review | 1 event in 4 matches 25%, but no reviewed exhibits were supplied |
| Prior commercial use | requirements, source, build, deployment, execution, transaction, observation | Execution falls within the cutoff, but the other six facts are absent |

The research list follows the direct observation route in the [signed review example](runtime/test_arguments.py).
The independent backup route in that example still has its own reconciliation rules. These checks apply
to the two AL-12 submission profiles. They do not change the other argument graphs or grant permission
to use an incomplete backup.

## What Lean establishes

* Every required category has a supported witness bound to the expected claim. Missing, unsupported,
  unknown, repeated and out-of-scope witnesses cannot produce a complete submission. Exhibit digests
  must be distinct within one packet. The fixture treats an exhibit as a separate evidence item per role.
* The order of records is immaterial. A six-item or seven-item list with a duplicated role fails even
  when all supplied items are marked supported. The general proofs cover lists of arbitrary lengths.
* [Research](AssuranceLean/EvidenceProfiles.lean) requires completeness, an approved citation,
  subject and cohort agreement, mapping, qualifiers and a current policy. The combined review
  also requires established arithmetic. Benchmark training stays forbidden. Equal arithmetic results
  can coexist with different replication records.
* [Prior use](AssuranceLean/Profiles.lean) requires completeness, a nonempty claim, an ordered interval
  within the reviewed cutoff and no unresolved adverse evidence. The single-reference result concerns
  a separate chart. It cannot fill a missing commercial-use fact.

The checker validates references and support under the admitted inputs. The host must authenticate
the source, scope, role, admission set and freshness. A digest alone cannot establish the truth of
an exhibit, independence of an observer, replication or a legal outcome.

## Submission interface

The [host adapter](runtime/profiles.py) takes a sequence of records with `kind`, `scope` and nonempty
`data` bytes. The reviewer supplies an independent set of current admission pins calculated with
`exhibit_pin(kind, scope, data)`. Never build trust from the unverified submission. The adapter hashes
the actual bytes and checks admission for the role, scope and digest. A research scope is the pin
of the exact reviewed row, including the source digest, revision and subject. Use `prior_scope` for
the subject, parent and child limitations, period and cutoff of a prior-use claim.

The [compiled interface](ContextGate.lean) receives an array of the mode and a batch of inputs.
Each witness contains `kind`, `scope`, `digest`, parsed `body` and Boolean `supported`. Pins use 64 lowercase
hexadecimal characters. Only the host issues admissions. The raw checker is a model evaluator.

| Mode | Input and result |
| --- | --- |
| `assertion` | An assertion with named `premises` returns a Boolean for the assertion gate. |
| `research` | A `claim` and `calculation` return `arithmetic`, `complete`, `missing` and `ready`. |
| `dossier` | A dossier with `scope` and named `facts` returns `timing`, `single`, `complete`, `missing` and `ready`. |

This replaces anonymous Boolean vectors. Rebuild submissions from admitted exhibits. Padding a list
or deriving names from position is invalid. Malformed rows fail individually. An empty missing list
alone is insufficient because duplicates and extras also invalidate the set. Use `ready` for technical
review eligibility. Host responses retain `action = hold` even for complete examples.

## Run the regression

From the project directory with the pinned Lean toolchain and runtime dependencies installed, run the following commands.

```sh
lake build context_check
lake env lean Tests/ContextControls.lean
python -B runtime/test_completeness.py ../validation/example-completeness.json
```

The [test oracle](runtime/test_completeness.py) enumerates absent, unsupported and supported
states for each role independently of the Lean lists. For otherwise valid claims the only passing
combination is full support in each profile. It also exercises old payloads, substitutions, reordering,
changed bytes, moved scopes and missing policy. The [paired runner](validate_context.py) performs the
kernel recheck, audit of allowed axioms, host tests and replay manifest generation.
