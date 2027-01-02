# From research preview to production use

The public preview demonstrates three parts of the Design Proof Language project together. AssuranceLean expresses a contract and checks its proof. AssuranceLib lets a second developer or agent discover and reuse that proof under its stated premises. AssuranceRuntime decides whether the current artifact, tenant, policy, time and evidence authorize an effect, and checks the observed result. The payment receipts illustrate where each claim ends. [Receipt explorer](examples/payment-receipts/index.html) · [Adapter assumptions](project/ADAPTERS.md)

Development currently uses internal implementations, automated controls and local replay. Independent reproduction and extension exercises follow completion of the tooling.

| Stage | Deliverable | Acceptance exercise |
| --- | --- | --- |
| Independent reproduction | The [tagged alpha](https://github.com/TriunaLabs/AssuranceLean/releases/tag/v0.16.0-alpha.1) has a hosted Linux replay, a clean Windows replay and a [reproduction exercise](REPRODUCE.md). | An engineer outside the project reproduces the rejected payment from a clean checkout, identifies its empty store, and explains which observations the theorem assumes are faithful. |
| Independent extension | A versioned Lake dependency, a typed effect interface for new domains, an adapter conformance suite and a review and deprecation process for shared rules. | A second team adds an effect without changing the core, rejects an incorrect implementation and imports a checked contribution into a separate project. |
| Operational pilot | Observe completion of an asynchronous render job. Compare the provider’s completion record with independently retrieved output and trusted job expectations. Begin with disposable staging jobs. | A reviewer can trace one completion, one mismatch and one indeterminate result to their evidence. After retries and lost acknowledgements the team can reconcile the outcome before considering enforcement. |
| Product integration (v0.16) | Expose the obligation, current evidence, decision, counterexample and uncovered effects where a user approves or reviews work. Assign owners for evidence, signing keys, recovery and the adapter. | Measure coverage of eligible effects, unexplained decisions, stale evidence, checking latency and total proof effort including setup and review. Establish operating targets from the pilot. |

## Language work for operational assurance

**Implemented locally — [general-purpose specification adequacy](project/ADEQUACY.md).** A study declares the requirements, permitted inputs and observations. The engine separates a checked disagreement, bounded agreement, proved agreement and unresolved evidence. The three-, five-, six- and seven-law refund stages are regression benchmarks. Synthetic union-count and evidence-routing studies exercise the same Lean interface.

**Implemented locally — [shared evidence and automatic revalidation](project/REVALIDATION.md).** Signed arrivals and scheduled deadlines reopen affected research and prior-commercial-use decisions. Local workers recover missed deadlines and preserve original receipts. Synthetic fixtures check targeted changes against full replay. Independent capture, external anchoring and reviewed policy migration remain open.

**Implemented locally — [review and resolution](project/RESOLUTION.md).** Each reopened decision needs current evidence, fresh follow-up records, resolved prerequisites and a signed review. The research and prior-use examples generate Lean proofs for each closure and check that removing its inspection blocks closure.

**Implemented locally — [minimum additional evidence](project/MINIMUM-EVIDENCE.md).** Lean searches each decision and its open prerequisites, then the whole queue. It identifies tied minimum sets, shared observations and cases where no permitted addition can clear the blocker at the current tick.

**Implemented locally — [derived evidence obligations](project/OBLIGATIONS.md).** Lean follows required dependencies to failed evidence groups and matches fresh observations without a prescribed remedy list for each decision. Research and prior-use examples check the paths, shared minima and signed closures.

**Implemented locally — [missing evidence requirements](project/EVIDENCE-ADEQUACY.md).** The adequacy engine tests stronger claims against historical approvals. It finds unsupported cases, selects minimum checks and isolates a counterexample for each omission. Research and prior-use examples require independent records about the same event.

**Implemented locally — [candidate generation](project/EVIDENCE-ADEQUACY.md#how-the-candidates-are-generated).** Structured claim terms bind to sources. Shared variables induce joins between compatible event identifiers. The signed replays check the resulting minimum policies against independent claim semantics. The [Rattle review](project/RATTLE-EVIDENCE.md) identifies the remaining assumptions about the evidence adapter.

**Implemented — [StateGraph and temporal specification adequacy](project/STATEGRAPH.md).** The search discovers stale tickets and approvals in research and prior-use examples. Lean checks the shortest counterexamples, minimum monitoring phases and an invariant for all finite histories of each repaired workflow.

**Implemented — [concurrent temporal adequacy](project/CONCURRENT.md).** The search checks every prefix of 666 schedules per profile. Lean finds minimum synchronization sets for current support and for a stronger receipt contract, then proves safety of the selected full policy for arbitrary finite modeled histories.

**Implemented — [transactional review conformance](project/TRANSACTIONAL-REVIEW.md).** SQLite runs the generated interleavings and live worker races. Lean checks the exported observations against the selected policy. Record authentication, time acquisition and fidelity of the host export remain assumptions.

**Implemented — [automatic generation of transactional alternatives](project/TRANSACTION-ALTERNATIVES.md).** The validator varies two SQLite statements, executes 16 designs and identifies a minimum set of schedules that exposes every observed safety defect at the implementation level. Lean checks first divergences, first safety failures, live histories and minimum coverage of faulty implementations.

**Implemented — [minimum transaction repair synthesis](project/TRANSACTION-REPAIRS.md).** The search generates 17 minimum repairs for 13 faulty designs per profile. Lean checks every minimum including ties, the counterexamples for cheaper candidates and fresh executions of all three resulting SQL designs.

**Implemented — [repairs derived from SQL structure and failed reviews](project/STRUCTURAL-REPAIRS.md).** The search uses relational keys, bindings and observed failures to propose local edits. Lean checks the motivating operations, the rendered SQL for every subset through minimum cost, the rejected histories and the fresh passing executions.

**Implemented — [persistent knowledge and checked transfers](project/KNOWLEDGE.md).** Research and prior commercial use exchange review counterexamples and minimum repair results under a shared transaction contract. Lean checks both directions and selective revalidation of their scoped applications.

**Implemented — [semantic transfer across implementations](project/SEMANTIC-TRANSFER.md).** A measured decision table connects 113 SQL trials to 34 event-log policies per direction. Lean checks fresh destination histories, shared counterexamples and dependency changes.

**Implemented — [universal semantic equivalence](project/UNIVERSAL-TRANSFER.md).** Lean proves the original pairs agree on every finite serialized history in the model. A new revision guard passes the probe table and fails on the fifth call in both directions.

**Implemented — [universal requirement correctness](project/REQUIREMENT-CORRECTNESS.md).** Lean checks every review implementation against an independent contract. In each domain, 19 SQL variants and four event policies satisfy it. The rest have checked counterexamples.

**Implemented — [universal repair synthesis](project/UNIVERSAL-REPAIRS.md).** Lean proves universal correctness, minimum edit cost and completeness of ties for repairs to 94 SQL variants and 30 event policies per domain.

**Implemented — [automated repair selection](project/REPAIR-SELECTION.md).** Lean verifies choices among 55 tied sources per domain against an explicit ranking policy and the original universal correctness and minimum-cost proofs.

**Implemented — [requirement evolution](project/REQUIREMENT-EVOLUTION.md).** Reconsideration invalidates 20 of 64 historical programs in each domain. Lean checks their failures and all minimum repairs against the expanded contract.

**Implemented — [requirement change discovery](project/REQUIREMENT-DISCOVERY.md).** Two of five generated inspection permissions invalidate 38 of 70 verified programs in each domain. Lean checks the failures and minimum repairs for every combination.

**Implemented — [requirement generation from implementation structure](project/REQUIREMENT-GENERATION.md).** Lean derives 228 obligations per domain from the original approval rule and the guards of 62 programs. It verifies 179 failures and the minimum backup checks for any subset of the new obligations.

**Implemented — [simultaneous check omissions](project/CHECK-COMBINATIONS.md).** Each reinforced catalog has 186 minimal failing pairs across 62 programs. Lean checks the failures and all minimum restorations, including ties.

| Order | Capability | What earns its place in the language |
| --- | --- | --- |
| Demonstrated locally | Versioned requirements and checked theorem links | The coverage report follows checked traces and joint implementation proofs through imports. It exposes unproved revisions, links that miss an explicitly requested revision and gaps in declared effects. Mapping business intent to a proposition and enumerating all real effect paths remain review responsibilities. [Coverage and traceability](project/LANGUAGE.md#inspect-requirement-coverage) |
| Demonstrated on two adapters | Typed external premises and dependencies | The [refund and export replay](project/EXTERNAL-PREMISES.md) identifies the affected guarantee and reason when a signed record is missing, expired or scoped to another tenant. A product pilot still needs independent evidence of writer coverage and consumer-path independence. |
| Demonstrated for a report handoff | Composition and correspondence to real effects | The [issuer and reviewer packages](examples/contract-composition/README.md) compose under an explicit proof, with controls for a dropped premise and excess authority. A product pilot still needs to establish mediation at the real read or commit boundary, account for uncovered paths, and exercise recovery after a lost acknowledgement. |
| Demonstrated for refunds | Inspection and portable receipts | A [signed refund receipt](project/RECEIPTS.md) supports standalone verification. The [change-impact and adequacy check](project/IMPACT.md) follows Lean dependency paths, searches for different outcomes under the same proof obligations and replays historical inputs against a candidate. Other effects still need their own observation and recovery controls. |

Scope, freshness and revocation already have concrete examples in AssuranceRuntime. Use them as acceptance cases for typed premises. This sequence gives each proposed command an observable purpose and leaves room to express a property as an ordinary Lean theorem when that suffices.

## Following shared evidence across workflows

**Evidence correspondence.** The [research and prior-use gates](project/CORRESPONDENCE.md) check
each structured exhibit against the reviewed target. Both gates remain prerequisites when a
review continues from saved context.

**AL-07 extension in progress.** The [local context broker](project/CONTEXT-REUSE.md) now rechecks
signed continuations, journal dependencies and both Lean reviews at build, restore, dispatch
and result acceptance. The [paired replay](evidence/broker.json) exercises invalidation during
use. [Selective recovery](evidence/recovery.json) follows approved evidence routes within one
scope across worker restarts. AL-07 remains partial. Next, test competing recovery workers,
then qualify a provider and measure the economics separately.

The [calibration history pilot](project/CASE-HISTORY.md) exercises another part of the longer-term operational trust architecture. Two independently approved workflows share a signed evidence revision. A reviewer can trace a correction forward to affected decisions and trace each decision back to the evidence available at acceptance. Moving this into a product requires an adapter that captures every relevant dependency, an integrity-protected history across policy and key changes, and a review process that records the disposition of each affected decision.

## Reference pilot — artifact delivery

A user waiting for a rendered video wants to know whether the promised output for **their job** is available. The proposed observer would read a staging job's completion record and retrieve the named artifact through the consumer-facing read path. It would record the job identity, expected artifact identity, observed digest, time and decision. Independent retrieval checks the published bytes. A trusted manifest binding those bytes to the intended job is an additional prerequisite. File availability alone leaves that binding open.

| Staging control | Expected observation |
| --- | --- |
| Completed job with a bound manifest and matching downloaded bytes | Record a match for that job and digest. |
| Completed job with a different artifact or a mismatched digest | Record a mismatch and preserve the expected and observed identities. |
| Output cannot be read, or the trusted job-to-artifact binding is missing | Record an indeterminate result and its cause. |
| A completion acknowledgement is lost and the same job is retried | Reconcile the provider state and observed bytes by job identity. Preserve the earlier observation. |

The [local read-only observer](project/ARTIFACT-OBSERVATION.md) now has its own Lean specification, proofs for all three verdicts, and eight controls that exercise real file reads. The operator supplies the trusted expected digest and the consumer-side file. The staging trial still needs independently authenticated manifests, live retrieval, evidence freshness and retry reconciliation. Enforcing publication also requires ownership of the publication boundary and a tested recovery path.

## Applying contracts across products

The language now supports workflow invariants, evidence classifications and typed effect contracts with named proof obligations. A checked circular collector illustrates why a product pilot still needs independent evidence. The [language gap assessment](project/LANGUAGE.md#critical-gaps-and-how-to-test-them) gives acceptance exercises for provenance, real commits, specification adequacy, recovery and composition.

The public examples use synthetic inputs and generic interfaces. A product team can implement its adapter, evidence sources and policies in a separate repository. Each integration needs its own account of how authenticated inputs and real effects correspond to the Lean types.

| User story | Candidate guarantee | What the application must supply |
| --- | --- | --- |
| An LLM drafts a reply and asks to send it | The modeled gate emits a send only for the current tenant and exact approved message. [Checked example](docs/LLMToolContract.lean) | Authenticated approval and exclusive mediation of the send tool. |
| A reviewer wants traceable citations in a generated report | Every accepted citation resolves to the exact quoted passage for a retrieved tenant, document and revision. [Proof and controls](https://triunalabs.github.io/AssuranceLean/#citations) | A versioned corpus, access decision and passage resolver. Whether the passage supports the claim needs additional evidence. |
| An agent can spend up to a team budget | Total reservations stay within budget across request histories, including retries. [Proof and controls](https://triunalabs.github.io/AssuranceLean/#spending) | Trusted prices, atomic reservations keyed by operation, and reconciliation with actual charges. |
| A workflow hands a task to another agent | Each issued grant is bounded by the parent’s actions, tenant, resource and validity window. These bounds compose across hops. [Proof and controls](https://triunalabs.github.io/AssuranceLean/#handoffs) | Authenticated identities, current grants and a check at every tool boundary. |

## Operational views

- A release operator could follow a prepared rollout through revocation to its final decision and see why an unrelated payment remained authorized. The signed inputs and decisions already come from the [live runtime example](project/runtime/demo_live.py).
- A Lean developer could select a goal, inspect the proposed rule and missing hypotheses, then export a checked proof or inspect a counterexample. The [agent workflow](project/AGENT-PROOFS.md) supplies the receipts and reusable module.

The remaining internal milestones include extending change impact beyond the refund pilot, recovery after lost acknowledgements and integration into product review workflows. Broader operational coverage and production readiness remain open.
