# Review a theorem’s external premises

A release engineer has two checked theorems and needs to know where each applies now. The refund cap covers histories through a serialized writer. The signed-export theorem characterizes when a job and its observed bytes match an authenticated producer binding. Each depends on a different external fact. [Try the tutorial](https://triunalabs.github.io/AssuranceLean/#premises)

```lean
assurance_premise SerializedWriter where
  scope := RefundSubject
  evidence := WriterObservation
  tenant := RefundSubject.tenant
  supports := fun w => w.contenderSawBusy && w.retriedFromCommittedBalance && w.allWritesMediated

assurance_dependency RefundCap on SerializedWriter using Refunds.refund_cap_from_capture
assurance_dependency SignedExport on IndependentRead using ExportProvenance.matched_iff_bound_bytes
```

The declaration checks the named theorem and audits its transitive axioms. The dependency carries the actual proof and typed premise. A separate proof, `ExternalPremise.supported_iff`, establishes that support is equivalent to the existence of admitted evidence with exactly the requested scope, a current window and a successful observation predicate. The runtime evaluates this rule for each dependency. [Premise semantics](AssuranceLean/ExternalPremise.lean) · [Concrete declarations and evaluator](AssuranceRuntime/OperationalPremises.lean)

| Evidence record | What the host authenticates | What the Lean evaluator checks |
| --- | --- | --- |
| Serialized refund writer | A writer audit signed with the configured authority key under the writer-specific payload type. | Tenant, policy, store, capture and writer source digest. The auditor reports contention, a retry from committed state, and coverage of every writer. |
| Independent export read | A read audit signed with the configured observer key under the reader-specific payload type. The example separately authenticates the producer’s manifest. | Tenant, policy, job and artifact name. The observer reports an independent consumer path and supplies a digest. |

Both use the half-open window `start ≤ now < expiry`. A verified signature for another tenant yields `wrongTenant`. A different subject within the same tenant yields `wrongScope`. An unreadable, malformed or unverified record supplies no admitted evidence. The receipt distinguishes an unverified submission from an absent record.

## Run the controls

From `project/` on the development branch, use Lean/Lake 4.35.0 and Python 3.11 or newer. Choose a fresh output directory.

```sh
python -m pip install -r runtime/requirements.txt
lake build premise_review refund_gate observe_signed_export
lake env leanchecker AssuranceRuntime.OperationalPremises
python -B runtime/demo_premises.py ../validation/premise-demo
```

The replay retains the public keys, signed records, observed refund and export receipts, and one review per scenario. It also compares the outcomes against the data displayed in the tutorial. Inspect an individual verdict in a new process:

```sh
python -B runtime/premise_review.py ../validation/premise-demo/request.json ../validation/premise-demo/roots.json --writer ../validation/premise-demo/writer-south.json --reader ../validation/premise-demo/reader-good.json --at 15
```

Both signatures verify here. The refund cap reports `needsReview / wrongTenant` and the export guarantee reports `supported`. Both report `proof: checked`. Drop the writer argument to see `missing`, or use `writer-expired.json` to see `expired` at the same time. The reader cases work symmetrically. Without `--at`, the command uses current Unix time. The generated examples use small synthetic ticks for repeatability.

## What the verdict covers

This is a read-only applicability check for the declared premise. The refund replay observes real contention in its disposable SQLite store. The fixture authority attests to the additional claim that every writer is mediated. The export replay hashes a separate local copy and uses distinct producer and observer keys. Deployment requires establishing who controls those paths. A supported read premise still requires running the signed-export comparison to decide whether the bytes match. The preview trusts the configured audit keys, clock, subject bindings and truth of those signed assertions. Revocation, a full inventory of external dependencies and an atomic check at a production effect boundary are separate concerns.
