# Writing and reviewing an assurance declaration

Import `AssuranceLean` in Lean 4.35.0. Each workflow, evidence or effects declaration names a model, two proof obligations and a conclusion that follows from both. Authors supply separately checked proofs of the obligations. A reader can inspect the statement before either proof exists.

| Command | Author supplies | Obligations | Established claim |
| --- | --- | --- | --- |
| `assurance_workflow` | State and request types, initial state, transition and invariant | `Initial`, `Preserves` | `Safe` holds after every finite request history from the initial state. |
| `assurance_evidence` | Expected and observed projections, a three-way classifier, and independent predicates for a match and a conflict | `MatchRule`, `ConflictRule` | `Complete` characterizes all three verdicts. Indeterminate means neither predicate holds. |
| `assurance_effects` | Input, output and effect types, precondition, result guarantee, permission per effect, and an implementation | `Guarantee`, `Allowed` | `Certified` proves the existing `Assurance.Implements` contract for this implementation. |

Each form accepts zero or more explicit parameters of the form `(name : TypeExpression)`. Later types can refer to earlier parameters. Each form requires a `host` string describing what the application must establish outside Lean.

## A first review

Open the [refund and export example](../docs/LanguageWalkthrough.lean). At the first `#assurance_explain RefundCap`, all three statements are open. Read the preservation obligation as “given any valid ledger and any next request, the updated ledger still respects this capture.”

```lean
assurance_discharge RefundCap.Initial proof (by intro captured; exact Nat.zero_le captured)
assurance_discharge RefundCap.Preserves proof (by
  intro captured ledger request within
  exact refund_step_within captured ledger request within)
assurance_establish RefundCap
#assurance_explain RefundCap
```

The final report gives the quantified guarantee, the names and status of its obligations, and the external host premise. The theorem `RefundCap.checked` can be applied to any capture and request list in another Lean proof. The commands require proofs of the exact named obligations and audit transitive axioms against the project’s existing allowlist of `propext`, `Quot.sound` and `Classical.choice`.

For observations, the export example feeds the judge two typed inputs. One supplies the requested file and manifest. The other supplies job completion and the consumer’s observed digest. Missing observations can remain explicit through `Option`. For effects, the [outbound message example](../docs/LLMToolContract.lean) returns an acceptance flag and a list of typed proposals. Its permission proof covers every emitted message, including its tenant, recipient and body.

From a checkout with the pinned toolchain on PATH:

```text
cd project
lake build
lake env lean ../docs/LanguageWalkthrough.lean
lake env lean ../docs/LLMToolContract.lean
lake env lean Tests/LanguageControls.lean
```

The last file checks concrete counterexamples to an unbounded refund transition, an always-matched observer and a draft-only tool that also emits a send. It also checks that establishing a workflow with a missing obligation fails and that a custom axiom cannot discharge that obligation.

## Connect a requirement revision to a checked theorem

The development branch adds `assurance_requirement` and `assurance_trace` after the tagged alpha. Here is the requirement that an architect can compare with the refund policy.

```lean
assurance_requirement RefundLimitV1 where
  id := "REQ-PAY-014"
  revision := "1"
  description := "Total refunds against a capture never exceed its captured amount."
  statement := ∀ (captured : Nat) (requests : List Request),
    total (requests.foldl (post captured) []) ≤ captured

assurance_trace refundLimitProof from RefundCap to RefundLimitV1
```

The requirement declares its own proposition. Lean checks that the established contract's guarantee and that proposition are definitionally equal, then exports `refundLimitProof : RefundLimitV1.statement` under the usual axiom allowlist. Use `#print refundLimitProof` to see the source theorem. An open contract or a changed statement with a different meaning fails the trace check. Logically equivalent statements that require a separate equivalence proof can also fail this first, deliberately narrow check.

Review the English description and the formal statement together. For example, a system that refuses every refund can still satisfy the cap. The progress condition for an eligible refund and the evidence that every production writer respects the gate are separate claims. The ID and revision are author-supplied metadata. Pin the Git revision to identify the reviewed text. Global ID uniqueness, review signatures and runtime bindings are open work. [Runnable example](../docs/LanguageWalkthrough.lean) · [Positive and negative controls](Tests/LanguageControls.lean)

### Check several requirements on one implementation

From `project/`, run `lake env lean ../docs/JointRequirements.lean`. The example models an allocator that divides ten units per lot between inspection and calibration. Each requirement is a predicate on the same candidate function and input. A single `Meets` theorem proves that the candidate satisfies every member for every input. [Runnable allocator example](../docs/JointRequirements.lean)

```lean
assurance_requirement_set Proposed for Allocator on Nat where
  id := "FUNDING" revision := "2" members := [Inspection, CalibrationV2, Budget]

assurance_assessment Revised of Proposed using allocate where
  scenario := 1
  applies := fun n => 0 < n
  succeeds := positiveFunding

#assurance_review Revised
```

| Assessment | Set finding | Implementation finding | Evidence |
| --- | --- | --- | --- |
| Original rules, allocate six and four | Feasible | Meets | The allocator meets both floors and the budget for every lot count. |
| Original rules, always allocate zero | Feasible | Fails | One funded lot violates the inspection floor. The first allocator still witnesses feasibility. |
| Revised rules, before discharge | Unresolved | Unresolved | The new revision has no submitted theorem yet. |
| Revised rules, after discharge | Minimal conflict | Fails | One lot needs six inspection units and five calibration units under a cap of ten. Removing any one requirement admits a working allocator for all lot counts. |

Use `assurance_discharge` to attach a theorem to a named obligation. `ConflictAt` rules out every candidate at the named scenario. `Conflict` rules out every candidate over the entire input domain. `MinimalConflict` additionally requires a feasible witness for each one-member omission. Minimality is relative to inclusion within the declared set. An unsuccessful proof attempt leaves the obligation unresolved. The report reads checked theorems and identifies their declarations.

### Find a conflict at a scenario

```lean
assurance_find_conflict FundingCore for Revised

assurance_discharge Revised.ConflictAt proof
  (Assurance.RequirementAssessment.conflictAt_of_core Revised FundingCore.checked)
```

The search reads the member predicates from the assessment's requirement set. At the declared input it simplifies those predicates and tries Lean's `omega` tactic for linear integer and natural-number arithmetic. Once it has a contradiction, it tries omitting each member in declaration order and keeps each omission that still yields a proof. At one lot the allocator search reports `INSPECTION@1, CALIBRATION@2, BUDGET@1`. The type of `FundingCore.checked` records both the subset's membership in the assessed revision and the impossibility of satisfying it at that input. The example uses that theorem to discharge the review obligation.

A search can return one conflicting subset even when several exist. A failed proof attempt reports `UNRESOLVED`; feasibility and minimality each need their own evidence. The original allocator supplies a feasibility witness, and the revised example proves minimality by exhibiting a working allocator for each one-rule omission.

`Applicable` proves the named scenario satisfies the assessment's precondition. `Progress` proves that every applicable input succeeds for this implementation. Both proofs together establish success at the named scenario. In the original assessment, one lot is eligible, and both allocations are positive for every positive lot count. The controls exercise a false precondition where the conditional proof succeeds while the progress witness stays unresolved. [Regression controls](Tests/RequirementSetControls.lean)

`Assurance.RequirementSet.changes Baseline Proposed` compares member IDs and revision labels. Here it reports only `CALIBRATION@1 → CALIBRATION@2`. Each set requires at least one member and distinct member IDs. Authors assign revisions and pin the reviewed predicates in source control. The proofs cover the Lean implementation and its declared input domain.

## Inspect requirement coverage

From `project/`, build the libraries and run the local report. The default scope combines the refund walkthrough, allocator and outbound tool examples with their imported declarations. Choose a fresh filename for each saved report.

```sh
lake build
python -B requirement_coverage.py --output coverage.json
python -B requirement_coverage.py --expect REQ-PAY-014@2-proposed --expect CALIBRATION@2 --output proposed.json
python -B requirement_coverage.py Tests/CoverageControls.lean --expect-effect CoverageControls.Delivery --strict
```

Pass one or more Lean files to select a different scope. Use distinct module filenames and build their library dependencies first. The command compiles the selected files into a temporary directory, imports them together and asks Lean for the registered declarations. In a Lean file importing `AssuranceLean`, `#assurance_coverage` prints the underlying inventory at the current point. The JSON report adds assessments and gaps. It records fully qualified names, contract obligations, implementation expressions, direct constant references, host premises and checked proof names.

| Finding | How to interpret it |
| --- | --- |
| Covered revision | A checked `assurance_trace` links a contract to that declaration, or one assessed implementation proves `Meets` for a set containing it. Each revision counts once. |
| Unproved revision | No qualifying implementation proof is registered in scope. An ordinary standalone theorem needs an explicit link to appear in this count. |
| Stale link | The checked evidence is for a revision other than the one selected by `--expect`. Revision labels have no implicit order. Each old proof keeps its original scope. |
| Failed or conflicting assessment | See `assessments` for the implementation and theorem, then `sets` for the member declarations. A failed joint assessment does not identify an individually failed member. |
| Uncovered effect | A declared `assurance_effects` contract has open obligations, lacks a requirement link, or misses a requested revision. `--expect-effect` additionally detects an absent contract by its fully qualified name. |

The default examples cover four of six revisions. Selecting the proposed revisions exposes the two older proof links. `LLMToolContract.Outbound` has a checked certificate and lacks a versioned requirement link. A complete internal control links the delivery contract and checks for zero gaps. The report covers the declared models. Identifying additional service calls or writers outside those models requires an independently maintained effect inventory.

The CLI exits 0 after a successful inspection, 1 under `--strict` when there are gaps or no requirements, and 2 for input or inspection errors. A strict run checks the whole selected scope, including historical and intentionally failing examples. Avoid assigning one ID and revision to multiple declarations. The inspector rejects that ambiguity.

### What can change while the proofs still pass?

Use `#assurance_dependencies` from `AssuranceLean.Dependencies` to follow an implementation through a requirement and its proofs. The refund example generates three alternative gates under the original three obligations. Five obligations still allow a refused retry after another booking. The sixth requires replay across every later sequence. The seventh rejects zero-unit requests even on supplied ledgers. Lean proves agreement on well-formed ledgers, while the generator finds differences when two rows have the same identifier and conflicting amounts. [Run the search and inspect historical outcomes](IMPACT.md)

## Check specification adequacy

Declare `assurance_adequacy` over a requirement set and inspect it with `#assurance_adequacy`. A study defines which inputs count and what a reviewer can observe. Two implementations may agree on a threshold while disagreeing on an exact value. The [engine guide](ADEQUACY.md) shows how to search for a witness, prove agreement, and keep an inconclusive finite search distinct from either proof.

## Evaluate an external premise

The [shared evidence replay](REVALIDATION.md) shows how alternative sources, challenges and replacements affect a scoped decision over time. Its adequacy study checks which rules determine readiness.

The development branch also supports `assurance_premise` and `assurance_dependency`. A premise declares its subject and observation types, tenant projection and acceptance predicate. A dependency names the external premise and a kernel-checked theorem. The runtime reports whether the scoped evidence supports applying that theorem. [Syntax, controls and trust boundary](EXTERNAL-PREMISES.md)

## Reuse a proof during discharge

For sequential contracts, AssuranceLib provides a typed `Stage` and `compose_ok_iff`. The author and reviewer packages declare their own premise types and prove their own acceptance rules. The integrator proves the joint policy using their public specifications. [Composition example and controls](../examples/contract-composition/README.md)

`assurance_search` searches local hypotheses and rules registered with `@[assurance_rule]` to depth eight. A successful search supplies a term to Lean's kernel. `assurance_prove` also introduces premises and decomposes common obligations. Use `#assurance_catalog` to inspect the registered rules, including their types and axiom dependencies. The earlier `assurance_contract` and `assurance_certify` commands are also available. [Proof construction](AssuranceLean/ProofConstruction.lean) · [Rule catalogue](AssuranceLib/Catalog.lean) · [Earlier syntax](AssuranceLean/Syntax.lean)

## Critical gaps and how to test them

The [signed export observer](SIGNED-EXPORTS.md) implements one provenance boundary. A host authenticates a producer manifest under a tenant- and policy-scoped key and hashes a separate consumer read. Lean checks the exact subject and digest. Source independence in arbitrary adapters, key revocation and repeated finalization still require explicit contracts.

| Priority | Gap | What can go wrong today | Acceptance test for a future extension |
| --- | --- | --- | --- |
| First | Evidence provenance, live authority and scope | A collector can supply one value under both source roles. A string describing independent collection, a current policy or a trusted clock imposes no runtime check. | Bind the producer’s expected digest to the job, artifact and policy using authenticated evidence. Obtain the observed digest through the consumer path. Missing independent evidence yields indeterminate. Substituting another tenant’s binding cannot produce a match. |
| First | Correspondence between a modeled effect and a real commit | A theorem about an emitted list cannot see a second writer, an omitted provider call, or a check followed by an unlocked write. The refund proof assumes a serialized history. | Require an adapter to declare its commit point and observed effects. Under contention or an injected extra write, either the committed history refines the model or the control detects the discrepancy. |
| Next | Independent specification and meaningful coverage | A classifier and its specification can agree on a circular rule. A false precondition also makes every effect obligation vacuous. | Require independently pinned product claims and positive reachability witnesses. An always-refusing implementation must fail a contract that requires an authorized action to succeed. |
| Next | Crash recovery, time and progress | The workflow construct proves safety over finite transitions. A workflow can preserve a cap forever while an accepted refund remains pending. An acknowledgement lost after provider settlement leaves the host uncertain. | Model an unknown settlement outcome, durable operation identity and a reconciliation path. Prove safety across retries and state the provider-response or fairness assumption needed for eventual resolution. |
| Next | Composition at an external effect boundary | The author and reviewer example carries both typed premise sets forward and proves authority containment for a modeled read. A package can still omit an assumption from its own specification. | Repeat the extension with an outside author. Compare actual reads at the product boundary with those allowed by the independently reviewed combined contract. |

The [circular collector control](Tests/LanguageControls.lean) demonstrates the first gap directly. Both projections are the identity, and the stated match predicate is self-equality. Lean correctly certifies that specification. An arbitrary observed value of 999 receives a match. A deployment needs authenticated observations and a separately reviewed statement of what matching means. Reproducing this distinction on a staging export is the next product test.
