# What do the requirements actually determine?

A specification can be feasible and still allow different answers to the same question. The adequacy engine asks whether every compliant implementation produces the same **observation** on a declared **domain**. A single contract can determine one observation while leaving another open.

The [native engine](AssuranceLean/Adequacy.lean) works with existing versioned `RequirementSet` declarations. The [host search](runtime/adequacy.py) enumerates functions, screens guarded substitutions and compares independently checked implementations. The host delegates proof construction and execution to domain adapters. Refunds exercise both layers.

The [evidence adequacy examples](EVIDENCE-ADEQUACY.md) use the same engine to find approved reviews that leave a stronger claim unsupported. Lean searches for a minimum set of checks and shows what slips through if each one is removed.

## Read the result

| Finding | Required evidence |
| --- | --- |
| Checked disagreement | Two implementations meeting the same requirements, an admitted input and different observations. |
| Bounded agreement | A nonempty list of probes and alternatives agreed with the reference. A larger search may find a difference. |
| Proved agreement | A compliant implementation exists, the domain is inhabited and all compliant implementations agree throughout the stated domain. |
| Unresolved | Missing feasibility, absent evidence, missing applicable input or an incomplete search without a decisive result. A tool failure is a failed run. |

A conflict belongs in [requirement-set analysis](LANGUAGE.md). An impossible specification cannot earn a positive adequacy result through vacuous agreement. A proved result is scoped to the model and its observer. It does not certify human intent, factual accuracy or the completeness of external evidence.

## Reproduce locally

From `project/`, use the pinned Lean toolchain and the Python environment in [the receipt guide](RECEIPTS.md). Choose fresh output paths. The first command runs the host controls, builds Lean and independently rechecks the study modules using `leanchecker`. The last two run all four refund stages with signed observations.

```sh
python -B validate_adequacy.py ../validation/studies.json
python -B runtime/test_refund_search.py ../validation/screen.json
python -B ../examples/partial-refunds/validate.py --receipts ../validation/benchmark/refunds
python -B runtime/test_refund_adequacy.py ../validation/benchmark
```

The optional `test_refund_search.py` command checks all four proposal sets against freshly evaluated Lean observations without compiling the alternatives. Use this as a quick check on the generator. The native studies and full refund suite run through `validate_preview.py`. The refund stage compiles each candidate separately and can take considerably longer than the examples.

## Define a study

Start with an implementation type, a versioned requirement set and its existing `Meets` predicate. Requirement inputs and observation inputs can differ. For instance a requirement might quantify over every transition while an observation asks for the last response after a sequence.

The [research example](Tests/AdequacyControls.lean) uses functions of two natural counts. Every estimate must cover each component and stay within their sum. The example names these requirements `Bounds` and the proof-carrying generator `model`.

```lean
assurance_adequacy Count of Bounds on (Nat × Nat) observing Nat where
  admits := fun _ => True
  observe := fun f x => f x.1 x.2

def counts : Count.Trial where
  reference := model 0
  alternatives := (List.range 32).map fun i => model (i+1)
  probes := [⟨(179,32), trivial⟩]

assurance_discharge Count.Gap proof (counts.gap_of_found (by decide))
#assurance_adequacy Count search counts
```

The search finds 211 and 210 for the same input. Each candidate satisfies the bounds for all inputs. The separate `BelowReported` study proves that all permitted counts are below 212 on this input. Neither result determines the true overlap. Only synthetic arithmetic is tested here.

- `AdequacyStudy.Candidate` pairs an implementation with a proof of every rule. `AdequacyStudy.candidates` filters proposals when compliance is decidable. Infinite requirements can instead use a parametric construction with a general proof.
- `Trial.findGap` visits probes first, then alternatives. Supply probes in increasing cost or length to prioritize simple witnesses. An observed difference from any pair implies that at least one must differ from the reference.
- `Trial.bounded_of_search` checks a finite negative result. `Trial.determined_of_coverage` lifts it only with proofs covering every admitted input and compliant model. `of_reference` supports direct proofs without enumeration.
- `afterHistory` runs each model's own transition from the given initial state. Use a tuple as the observation when decisions and effects both matter.
- `#assurance_adequacy` audits the named proof and its proposition, then optionally displays a search. The printed search is diagnostic. The theorem behind `assurance_discharge` supplies the kernel certificate.

## Evidence routing example

The synthetic prior-use study enumerates four routing policies over two feature-flag states. It checks each policy against the entire first contract over all eight Boolean inputs. Two pass. They disagree when a deployment and an execution record exist but the feature was disabled. Adding an enablement requirement makes the review decision unique in this model. The inputs are hypothetical. No statute, actual commercial event, witness independence or legal consequence is established.

For a real extension, model missing, disputed and stale evidence separately. Keep approval of an evidence packet distinct from truth of its contents. Research and prior-use profiles should supply their own observation types, scopes, revision bindings and trusted premise checks.

## Refund regression benchmark

| Laws | Search proposals | Distinct checked alternatives | Where the first disagreement can occur |
| ---: | ---: | ---: | --- |
| 3 | 27 | 3 | Immediate retries and false acknowledgements |
| 5 | 114 | 5 | Retry after another booking |
| 6 | 114 | 3 | Supplied zero-unit entry |
| 7 | 306 | 2 | Supplied conflicting entries for one ID |

The [seven-rule study](Tests/RefundAdequacy.lean) proves agreement on all positive, unique-ID, within-cap ledgers using the reconstruction and persistence proofs. A second observation covers both ledger state and the next decision after any finite history from empty. The [refund adapter](runtime/refund_adequacy.py) reports histories from empty separately from arbitrary supplied ledgers. A supplied ledger can be well formed. The regression controls check that every observed disagreement at six or seven laws violates receipt admission.

Open `refund-benchmark.json` in the benchmark directory for a summary of the four stages, counts by scope, changed projections on signed inputs, and hashes of the full reports. Difference counts are listed in candidate order, so the same probe may appear for more than one alternative.

Each [refund report](IMPACT.md) keeps its paired comparison and adds `engine.scopes`. The scope records its status, probe count, checked comparisons and any universal theorem. `engine.feasibleWitness` names the verified baseline. `engine.requirements` identifies the obligations. The full theorem fingerprints, dependency graph, generated modules and historical projections remain in the enclosing report.

## Adapter boundary

An adapter must pin the requirement revisions, semantics of shared definitions, toolchain and admissible axioms before calling `assess`. Supply baseline and candidate observations in exactly the same input order. Classify each input into one scope. Supply only agreement theorems proved for that exact scope and observer. A confirmation callback must check both sides of a distinguishing observation. A new adapter must bind all output fields it reports as proved.

The Python layer checks inventory consistency and reports diagnostics. It trusts the adapter to build and audit proofs, bind theorem identities, and authenticate the input and observer. Never treat a caller-provided proof dictionary or raw JSON as a certificate. The refund adapter compiles local Lean source, checks agreement of the theorem statements, rechecks the modules and certifies the distinguishing decisions by reduction. Ledger totals are measured by the executable observer. Review supplied source before running it.

The search grammar and probe bounds are explicit. Equivalent observed signatures can conceal differences on other inputs. A rejected screen, unsuccessful proof attempt or absent counterexample alone cannot establish universal agreement.
