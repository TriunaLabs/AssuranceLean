# AssuranceLean baseline and requirement gaps

Frozen at [a5c4bd1](https://github.com/TriunaLabs/AssuranceLean/tree/a5c4bd169246967fb41f6f9850065bb21d058a8e) on main. See [the engineering assessment](BASELINE.md) for the first increment, evidence and unresolved decisions.
The source is the 2026-12-30 consolidation, SHA-256 `8e37b696c85a0e2d1b56448516bf779bedfe48718a6587c4a81869eee2c12c85`.

## Evidence index

Each key links the closest implementation and a related check. These are reuse points. For candidate, blocked or port rows there is no identified upstream acceptance test of the full obligation. For existing-unverified rows the final column gives the outstanding work beyond the evidenced subset. No row carries production authorization.

| Key | Implementation | Test or replay | Scope at baseline |
| --- | --- | --- | --- |
| base | [source](project/validate_preview.py) | [check](.github/workflows/preview.yml) | Linux preview replay |
| ledger | [source](project/runtime/revalidation.py) | [check](project/runtime/test_revalidation.py) | Scoped signed pins and immutable receipts |
| proof | [source](project/AssuranceLean/Revalidation.lean) | [check](project/Tests/RevalidationControls.lean) | Required groups, alternative pins, challenge veto and prefix stability |
| watch | [source](project/runtime/automatic_revalidation.py) | [check](project/runtime/test_automatic_revalidation.py) | Local synchronous monitor and full replay audit |
| time | [source](project/AssuranceLean/AutomaticRevalidation.lean) | [check](project/Tests/RevalidationControls.lean) | Stability between deadlines |
| receipt | [source](project/runtime/refund_receipt.py) | [check](project/runtime/test_refund_receipt.py) | Refund receipt verification |
| model | [source](project/AssuranceLean/Adequacy.lean) | [check](project/Tests/AdequacyControls.lean) | Scoped alternatives and distinguishing observations |
| impact | [source](project/AssuranceLean/Dependencies.lean) | [check](project/Tests/RefundBehavior.lean) | Dependency export for refund proofs |
| req | [source](project/AssuranceLean/RequirementSets.lean) | [check](project/Tests/RequirementSetControls.lean) | Versioned joint requirements |
| lean | [source](project/AssuranceLean/Language.lean) | [check](project/Tests/LanguageControls.lean) | Language and declaration controls |
| tx | [source](project/AssuranceRuntime/Refunds.lean) | [check](project/Tests/Refunds.lean) | Modeled refund effects |
| auth | [source](project/runtime/authority.py) | [check](project/runtime/test_authority.py) | Local authority checks |
| lib | [source](project/AssuranceLib/Contracts.lean) | [check](project/Tests/Library.lean) | Example contracts |
| route | [source](project/AssuranceRuntime/Adapter.lean) | [check](project/Tests/Adapters.lean) | Example adapter contracts |
| cover | [source](project/AssuranceLean/Coverage.lean) | [check](project/Tests/CoverageControls.lean) | Requirement coverage |
| agent | [source](project/AssuranceRuntime/LLMContracts.lean) | [check](project/Tests/AgentCounterexamples.lean) | Agent contract examples |
| export | [source](project/runtime/observe_signed_export.py) | [check](project/runtime/test_signed_export.py) | Signed export observation |
| review | [source](project/AssuranceRuntime/ReportReview.lean) | [check](project/Tests/ProofAtlas.lean) | Review and dispatch proof catalogue |
| use | [source](project/AssuranceLean/Knowledge.lean) | [check](project/Tests/KnowledgeTransfer.lean) | Cross-profile discovery and current use |
| equiv | [source](project/AssuranceLean/UniversalTransfer.lean) | [check](project/Tests/UniversalTransfer.lean) | Modeled history equivalence |
| repair | [source](project/AssuranceLean/UniversalRepair.lean) | [check](project/Tests/UniversalRepair.lean) | Minimum modeled repairs |
| reuse | [source](project/AssuranceLean/ProofConstruction.lean) | [check](project/Tests/Construction.lean) | Construction examples |
| graph | [source](project/AssuranceLean/StateGraph.lean) | [check](project/Tests/TemporalAdequacy.lean) | Temporal traces |
| missing | [source](project/AssuranceLean/MinimumEvidence.lean) | [check](project/Tests/MinimumEvidenceControls.lean) | Finite evidence search |
| history | [source](project/AssuranceRuntime/CaseHistory.lean) | [check](project/runtime/demo_case_history.py) | Calibration replay |
| study | [source](project/AssuranceLean/Obligations.lean) | [check](project/Tests/ObligationControls.lean) | Example evidence obligations |
| race | [source](project/AssuranceLean/Concurrent.lean) | [check](project/Tests/ConcurrentAdequacy.lean) | Interleaving examples |
| refund | [source](project/AssuranceRuntime/RefundRequirement.lean) | [check](project/Tests/RefundRetryLaw.lean) | Refund retry regression |

## Requirement ledger

Priority follows the proposed workstream or inherited entry. Cross-cutting rows use the relevant stream as a planning estimate. AL-15 applies to each delivered slice. Dependencies include the owning stream for subordinate IDs. The short GEN references resolve to AL-GEN. External interfaces and the retry comparator remain distinct. Related controls overlap, so counts measure traceability only.

| ID | Priority | Depends on | Key | Baseline status | Remaining work |
| --- | --- | --- | --- | --- | --- |
| AL-00 | P0 | - | base | existing-unverified | Inventory and contract binding. Record accepted revision and reviewer decision |
| AL-01 | P0 | AL-00 | ledger | existing-unverified | Evidence kernel. Generalize beyond scoped pin policies |
| AL-01.1 | P0 | AL-01 | ledger | existing-unverified | Revision records. Bind producer, purpose, sensitivity and typed edges |
| AL-01.2 | P0 | AL-01 | use | existing-unverified | Independent verdicts. Persist coverage, correspondence and separate current applicability |
| AL-01.3 | P0 | AL-01 | ledger | existing-unverified | Encoding and history. Bound parsing, reject duplicate keys and quarantine collisions |
| AL-02 | P0 | AL-01 | lean | existing-unverified | Proof engine. Add common receipt and independent witness checks |
| AL-02.1 | P0 | AL-02 | lean | existing-unverified | Native preflight. Distinguish unavailable tactics from false targets |
| AL-02.2 | P0 | AL-02 | model | existing-unverified | Challenge search. Replay premises and negated goal against separate oracle |
| AL-02.3 | P0 | AL-02 | route | existing-unverified | Implementation correspondence. Pin intent, symbol, build and observed effect together |
| AL-02.4 | P0 | AL-02 | impact | existing-unverified | Dependency export. Stream verified transitive references and repair costs |
| AL-03 | P0 | AL-01, AL-02 | watch | existing-unverified | Continuous evaluation. Extend local monitor to selectors and durable jobs |
| AL-03.1 | P0 | AL-03 | watch | existing-unverified | Change fences. Fence unmapped partitions and late workers |
| AL-03.2 | P0 | AL-03 | ledger | existing-unverified | Impact traversal. Compare old and new selector topology |
| AL-03.3 | P0 | AL-03 | watch | candidate | Scheduling. Persist job leases, resource ceilings and retry decisions |
| AL-04 | P0 | AL-01, AL-03 | tx | existing-unverified | Runtime admission. Unify scoped grants, budgets, observation and recovery |
| AL-04.1 | P0 | AL-04 | tx | existing-unverified | Atomic consumption. Bind full request and reconcile uncertain external results |
| AL-04.2 | P0 | AL-04 | auth | existing-unverified | Shared control rules. Model recovery domains and measured coverage |
| AL-04.3 | P0 | AL-04 | receipt | existing-unverified | API versioning. Provide common typed admission and effect receipts |
| AL-05 | P1 | AL-01, AL-02, AL-03, AL-04 | lib | existing-unverified | Enterprise contracts. Add reusable invariants and provider correspondence |
| AL-05.1 | P1 | AL-05 | lib | existing-unverified | Library. Supply checked industry rules with adverse fixtures |
| AL-05.2 | P1 | AL-05 | route | candidate | Infrastructure. Compare plan, observation and authorized changes |
| AL-05.3 | P1 | AL-05 | route | candidate | Rust. Bind extractor output to compiled symbols |
| AL-06 | P1 | AL-01, AL-02, AL-03, AL-04, AL-05 | cover | candidate | Change assurance. Qualify analyzers and protected merge evidence |
| AL-06.1 | P1 | AL-06 | cover | candidate | Delta integrity. Bind immutable tree, test provenance and rule coverage |
| AL-06.2 | P1 | AL-06 | cover | integration-blocked | Review surfaces. Obtain authorized IDE and CI adapters |
| AL-06.3 | P1 | AL-06 | watch | candidate | Security maintenance. Track advisory revisions through deployed inventory |
| AL-07 | P1 | AL-01, AL-02, AL-03, AL-04 | agent | candidate | Context protection. Establish managed resume and lineage coverage |
| AL-07.1 | P1 | AL-07 | agent | candidate | Context labels. Implement permitted transformation and sink rules |
| AL-07.2 | P1 | AL-07 | base | integration-blocked | Continuation. Pin accepted revision and receiver policy |
| AL-07.3 | P1 | AL-07 | agent | candidate | Skill supply. Validate skill origin, capabilities and withdrawal |
| AL-08 | P1 | AL-04, AL-07 | agent | candidate | Semantic egress. Define scoped acquisition and disclosure contracts |
| AL-08.1 | P1 | AL-08 | agent | candidate | Composition. Accumulate recipient disclosure over windows |
| AL-08.2 | P1 | AL-08 | route | integration-blocked | Enforcement. Verify actual acquisition and outbound interception |
| AL-08.3 | P1 | AL-08 | cover | candidate | Egress coverage. Independently observe delivery and missing routes |
| AL-09 | P1 | AL-04, AL-06, AL-07 | export | candidate | Model custody. Trace replica lineage, domain separation and raw access |
| AL-10 | P1 | AL-04, AL-06 | auth | candidate | Temporal privilege. Model effective assignments and revocation observations |
| AL-10.1 | P1 | AL-10 | auth | candidate | Native scopes. Preserve conditional deny and unknown decisions |
| AL-10.2 | P1 | AL-10 | time | candidate | Lease composition. Check cumulative and sequential conflicts |
| AL-10.3 | P1 | AL-10 | route | integration-blocked | Connector pilot. Obtain scoped approved integration fixtures |
| AL-11 | mixed | AL-01, AL-02, AL-03, AL-04 | use | existing-unverified | Reasoning and transfer. Reproduce inherited experiments in this checkout |
| AL-11.1 | mixed | AL-11 | model | existing-unverified | Reasoning. Separate challenge, model error and uncertainty |
| AL-11.2 | mixed | AL-11 | reuse | candidate | Curricula. Replay inherited lemmas with withheld exercises |
| AL-11.3 | mixed | AL-11 | equiv | existing-unverified | Method transfer. Recheck mapping and changed empirical scope |
| AL-11.4 | mixed | AL-11 | graph | existing-unverified | Actions. Certify generated moves and publication separately |
| AL-11.5 | mixed | AL-11 | model | candidate | Perturbations. Freeze independent comparative protocol |
| AL-12 | P1 | AL-01, AL-02, AL-03, AL-04 | study | existing-unverified | Evidence profiles. Complete profile-specific obligations and benchmark replay |
| AL-12.1 | P1 | AL-12 | study | existing-unverified | Research. Bind individual citations, arithmetic and cohort mapping |
| AL-12.2 | P1 | AL-12 | ledger | existing-unverified | Legal and patent. Check custody, claim charts and route-specific evidence |
| AL-13 | P1 | AL-01, AL-02, AL-03, AL-04 | history | integration-blocked | Assurance views. Obtain current interface and verify authorized projections |
| AL-14 | P2 | AL-01, AL-02, AL-03, AL-04 | route | candidate | Domain examples. Exercise reusable vertical profiles |
| AL-14.1 | P2 | AL-14 | route | candidate | Document workflow. Add synthetic multi-stage processing checks |
| AL-14.2 | P2 | AL-14 | graph | candidate | Virtual robotics. Bind numerical bounds to simulation traces |
| AL-14.3 | P2 | AL-14 | refund | existing-unverified | Other fixtures. Reconcile payment comparator and cross-profile examples |
| AL-15 | P0 | AL-00 | base | existing-unverified | Release evidence. Measure recovery, coverage and resource use across slices |
| AL-GEN-001 | P0 | AL-11 | model | local-prototype-port-needed | Expose propositional witness API and independent entailment check |
| AL-GEN-002 | P0 | AL-11 | lean | local-prototype-port-needed | Check tactic prerequisites per theorem |
| AL-GEN-003 | P0 | AL-11 | impact | existing-unverified | Schedule changed proofs by recorded dependency |
| AL-GEN-004 | P0 | AL-11 | use | existing-unverified | Track empirical fit independently of proof status |
| AL-GEN-005 | P1 | AL-11 | model | candidate | Register competing hypotheses and falsifiers |
| AL-GEN-006 | P1 | AL-11 | model | candidate | Distinguish observation noise from structural disagreement |
| AL-GEN-007 | P1 | AL-11 | missing | candidate | Queue unanswered evidence questions |
| AL-GEN-008 | P1 | AL-11 | review | candidate | Scope reviewer guidance without granting authority |
| AL-GEN-009 | P1 | AL-11 | lean | candidate | Derive exercise coverage by skill |
| AL-GEN-010 | P1 | AL-11 | equiv | existing-unverified | Prove transfers under explicit scope embeddings |
| AL-GEN-011 | P2 | AL-11 | reuse | candidate | Measure repair with reused lemmas removed |
| AL-GEN-012 | P0 | AL-11 | auth | integration-blocked | Authenticate continuation across sessions |
| AL-GEN-013 | P0 | AL-11 | receipt | local-prototype-port-needed | Pin revisioned learning units and test fidelity |
| AL-GEN-014 | P0 | AL-11 | req | local-prototype-port-needed | Check proposed targets against modeled objectives |
| AL-GEN-015 | P0 | AL-11 | agent | local-prototype-port-needed | Account for bounded investigation resources |
| AL-GEN-016 | P0 | AL-11 | reuse | local-prototype-port-needed | Verify composed exercise transfer |
| AL-GEN-017 | P0 | AL-11 | watch | local-prototype-port-needed | Replay proof applicability after model drift |
| AL-GEN-018 | P0 | AL-11 | model | local-prototype-port-needed | Commit falsification tests before observing answers |
| AL-GEN-019 | P0 | AL-11 | missing | local-prototype-port-needed | Retain deferred questions across method changes |
| AL-GEN-020 | P0 | AL-11 | reuse | local-prototype-port-needed | Require evidence for method changes and lineage |
| AL-GEN-021 | P0 | AL-11 | repair | local-prototype-port-needed | Recheck repaired reasoning against revised knowledge |
| AL-GEN-022 | P0 | AL-11 | review | local-prototype-port-needed | Track corrective feedback across learner revisions |
| AL-GEN-023 | P0 | AL-11 | lean | local-prototype-port-needed | Gate generated conjectures and new proof patterns |
| AL-GEN-024 | P1 | AL-11 | graph | candidate | Check cross-domain state-machine assumptions |
| AL-GEN-025 | P1 | AL-11 | impact | candidate | Schedule inquiry under lineage invalidation |
| AL-GEN-026 | P1 | AL-11 | reuse | candidate | Replay invention history under changed scope |
| AL-GEN-027 | P1 | AL-11 | model | candidate | Check identifiability after executable reuse |
| AL-GEN-028 | P1 | AL-11 | model | candidate | Separate unique candidate from observed coverage |
| AL-GEN-029 | P1 | AL-11 | equiv | candidate | Require target agreement beyond internal proof |
| AL-GEN-030 | P1 | AL-11 | review | candidate | Record why guidance is retained or rejected |
| AL-GEN-031 | P1 | AL-11 | model | candidate | Retain unexplored predictor alternatives |
| AL-GEN-032 | P1 | AL-11 | repair | candidate | Bind superseded rationale to replacement proof |
| AL-GEN-033 | P1 | AL-11 | review | candidate | Distinguish justified retention from correction |
| AL-GEN-034 | P1 | AL-11 | cover | candidate | Separate qualification from exhaustive alternatives |
| AL-GEN-035 | P1 | AL-11 | graph | candidate | Check predictions made before actions |
| AL-GEN-036 | P1 | AL-11 | graph | candidate | Distinguish absent plan from violated commitment |
| AL-GEN-037 | P1 | AL-11 | time | existing-unverified | Recheck affected choices at constraint boundaries |
| AL-GEN-038 | P1 | AL-11 | ledger | candidate | Reconstruct sufficient evidence after reset |
| AL-GEN-039 | P1 | AL-11 | ledger | existing-unverified | Isolate world and edition when dependencies change |
| AL-GEN-040 | P1 | AL-11 | watch | existing-unverified | Detect changed grounds for an unchanged answer |
| AL-GEN-041 | P1 | AL-11 | model | candidate | Produce loss witnesses for reduced handoffs |
| AL-GEN-042 | P1 | AL-11 | model | candidate | Separate uniqueness from example agreement |
| AL-GEN-043 | P1 | AL-11 | equiv | candidate | Prove rule translation after evidence removal |
| AL-GEN-044 | P1 | AL-11 | graph | candidate | Check all reachable terminal states |
| AL-GEN-045 | P1 | AL-11 | watch | existing-unverified | Re-evaluate world conclusions after withdrawal |
| AL-GEN-046 | P1 | AL-11 | equiv | candidate | Prove merged memory preserves future responses |
| AL-GEN-047 | P1 | AL-11 | graph | existing-unverified | Check intermediate moves and atomic publication |
| AL-GEN-048 | P1 | AL-11 | missing | candidate | Prove lower bounds for distinguishing probes |
| AL-GEN-049 | P1 | AL-11 | graph | candidate | Derive and certify a transition catalogue |
| AL-GEN-050 | P1 | AL-11 | route | candidate | Verify taught operation at receiving adapter |
| AL-GEN-051 | P1 | AL-11 | graph | candidate | Prove completeness of reachability bounds |
| AL-GEN-052 | P0/P1 | AL-11 | model | local-prototype-port-needed | Port survivor and shortest lesson checks |
| AL-GEN-053 | P0/P1 | AL-11 | model | local-prototype-port-needed | Port unique decoding and minimal exam checks |
| AL-GEN-054 | P1 | AL-11 | model | local-prototype-port-needed | Verify overlay isolation and unchanged inputs |
| AL-GEN-055 | P1 | AL-11 | model | local-prototype-port-needed | Validate bounded novelty under equal controls |
| AL-GEN-056 | P1 | AL-11 | model | local-prototype-port-needed | Certify probe partitions and survivor counts |
| AL-GEN-057 | P1 | AL-11 | model | candidate | Require preregistration and independent causal controls |
| AC-01 | P0 | AL-01 | ledger | existing-unverified | Reject mismatched identity and replay exact history across schemas |
| AC-02 | P0 | AL-01 | proof | existing-unverified | Evaluate complete alternative arguments and defeated negative reads |
| AC-03 | P0 | AL-02 | lean | existing-unverified | Bind environment, dependencies, mutation and diagnostic controls |
| AC-04 | P0 | AL-01 | use | existing-unverified | Deny model mismatch while retaining theorem |
| AC-05 | P0 | AL-03 | watch | existing-unverified | Compare selective and full recomputation after topology changes |
| AC-06 | P0 | AL-03 | watch | existing-unverified | Preserve pending ranges across restart and fence stale workers |
| AC-07 | P0 | AL-04 | tx | existing-unverified | Check consumption, budget, crash recovery and unmanaged paths |
| AC-08 | P0 | AL-02 | model | existing-unverified | Validate countermodels and limit claims to searched domain |
| AC-09 | mixed | AL-07 | agent | candidate | Prevent untrusted input from changing authority |
| AC-10 | mixed | AL-11 | use | existing-unverified | Replay inherited reasoning controls on held-out worlds |
| AC-11 | P1 | AL-06 | cover | candidate | Verify protected merge and qualified coverage |
| AC-12 | P1 | AL-07 | agent | integration-blocked | Replay restricted continuation at authorized receiver |
| AC-13 | P1 | AL-08 | route | candidate | Check acquisition, dispatch and composite disclosure |
| AC-14 | P1 | AL-09 | auth | candidate | Verify replica custody and reachability |
| AC-15 | P1 | AL-10 | auth | integration-blocked | Observe scoped effective privilege and revocation |
| AC-16 | P1 | AL-12 | study | existing-unverified | Independently check research and legal packets |
| AC-17 | P1 | AL-13 | history | integration-blocked | Verify accessible current views and stale warnings |
| AC-18 | P0 | AL-15 | base | candidate | Measure performance, errors and recovery on declared workloads |
| K-01 | P0 | AL-01 | proof | existing-unverified | Bind every group to a checked argument instance |
| K-02 | P0 | AL-01 | proof | existing-unverified | Preserve independent routes and enforce applicable vetoes |
| K-03 | P0 | AL-01 | ledger | existing-unverified | Prove grounding beyond host cycle rejection |
| K-04 | P0 | AL-03 | proof | existing-unverified | Extend noninterference to complete selector registration |
| K-05 | P0 | AL-03 | watch | existing-unverified | Prove incremental equality over finite grounded policies |
| K-06 | P0 | AL-02 | model | existing-unverified | Verify premise satisfaction and countermodel scope |
| K-07 | P0 | AL-04 | auth | existing-unverified | Check exact stale grants, principal and deadlines jointly |
| K-08 | P0 | AL-01 | proof | existing-unverified | Extend prefix theorem to stored decision and migration replay |
| CG-I01 | P1 | AL-07 | agent | integration-blocked | Bind resume grant to exact lineage |
| CG-I02 | P1 | AL-07 | agent | candidate | Preserve restrictions through each transform |
| CG-I03 | P1 | AL-07 | export | candidate | Exclude protected bytes from declared sinks |
| CG-I04 | P1 | AL-07 | route | candidate | Bind observed operation to consumed grant |
| CG-I05 | P1 | AL-07 | watch | candidate | Fence dispatch after rewind and cache reuse |
| CG-I06 | P1 | AL-07 | ledger | candidate | Reject incomplete lineage under bounded parsing |
| CG-I07 | P1 | AL-07 | base | integration-blocked | Require authorized contract patch flow |
| CG-I08 | P1 | AL-07 | agent | integration-blocked | Hold when receiver context is incomplete |
| CG-I09 | P1 | AL-07 | export | candidate | Reject signed but unauthorized context |
| CG-I10 | P1 | AL-07 | history | candidate | Display separate current and historical state |
| CG-I11 | P1 | AL-07 | ledger | candidate | Fence conflicting imports atomically |
| CG-I12 | P1 | AL-07 | auth | candidate | Check isolated object and cache access |
| SEA-I01 | P1 | AL-08 | route | candidate | Gate source reads before acquisition |
| SEA-I02 | P1 | AL-08 | route | candidate | Bind allow to actual outgoing bytes and recipient |
| SEA-I03 | P1 | AL-08 | agent | candidate | Preserve labels across transformations |
| SEA-I04 | P1 | AL-08 | agent | candidate | Hold on unknown parents and labels |
| SEA-I05 | P1 | AL-08 | race | candidate | Serialize composite disclosure accounting |
| SEA-I06 | P1 | AL-08 | watch | candidate | Fence dispatch on generation change |
| SEA-I07 | P1 | AL-08 | auth | candidate | Reject authority copied across recipients |
| SEA-I08 | P1 | AL-08 | export | candidate | Limit telemetry to permitted fields |
| SEA-I09 | P1 | AL-08 | route | candidate | Distinguish proposal, send, receipt and retention |
| SEA-I10 | P1 | AL-08 | watch | candidate | Compare egress cache to independent oracle |
| SEA-I11 | P1 | AL-08 | cover | candidate | Report unobserved routes explicitly |
| SEA-I12 | P1 | AL-08 | ledger | candidate | Invalidate active use and retain history |
| SEA-I13 | P1 | AL-08 | agent | candidate | Limit parsing and processing cost |
| SEA-I14 | P1 | AL-08 | route | candidate | Prove denial prevents broker dispatch |
| SEA-T01 | P1 | AL-08 | route | candidate | Check request semantics before transfer |
| SEA-T02 | P1 | AL-08 | route | candidate | Observe zero denied reads |
| SEA-T03 | P1 | AL-08 | agent | candidate | Propagate source labels through derived content |
| SEA-T04 | P1 | AL-08 | race | candidate | Aggregate linked disclosures by window |
| SEA-T05 | P1 | AL-08 | route | candidate | Recheck redirected recipients and fields |
| SEA-T06 | P1 | AL-08 | cover | integration-blocked | Measure bypass routes independently |
| SEA-T07 | P1 | AL-08 | watch | candidate | Revoke cached permits after changes |
| SEA-T08 | P1 | AL-08 | export | candidate | Test telemetry for reusable secrets |
| SEA-T09 | P1 | AL-08 | export | candidate | Refuse unauthenticated provenance |
| SEA-T10 | P1 | AL-08 | agent | candidate | Bound ambiguous or oversized inputs |
| SEA-T11 | P1 | AL-08 | tx | candidate | Reconcile partial transmission before retry |
| SEA-T12 | P1 | AL-08 | auth | integration-blocked | Verify permitted downstream uses |
| SEA-T13 | P1 | AL-08 | agent | candidate | Gate model and tool outputs |
| SEA-T14 | P1 | AL-08 | export | candidate | Isolate telemetry identifiers by purpose |
| SEA-T15 | P1 | AL-08 | cover | candidate | Measure classification errors independently |
| MG-01 | P1 | AL-09 | export | candidate | Track replicas under current labels |
| MG-02 | P1 | AL-09 | cover | candidate | Verify destination controls for asset class |
| MG-03 | P1 | AL-09 | auth | candidate | Separate inference from raw access |
| MG-04 | P1 | AL-09 | auth | candidate | Check transfer limits and independent approval |
| MG-05 | P1 | AL-09 | agent | candidate | Prevent tenant or model privilege escalation |
| MG-06 | P1 | AL-09 | export | candidate | Propagate asset restrictions to derivatives |
| MG-07 | P1 | AL-09 | graph | candidate | Verify bounded single-domain compromise model |
| MG-08 | P1 | AL-09 | watch | candidate | Invalidate dependent asset grants synchronously |
| MG-09 | P1 | AL-09 | export | candidate | Bind asset signer policy to exact manifest |
| MG-10 | P1 | AL-09 | cover | candidate | Require fresh independent asset observations |
| MG-11 | P1 | AL-09 | export | candidate | Redact asset credentials from projections |
| MG-12 | P1 | AL-09 | tx | candidate | Reconcile uncertain asset operations |
| IG-01 | P1 | AL-10 | auth | candidate | Require explicit tenant mappings |
| IG-02 | P1 | AL-10 | auth | candidate | Distinguish eligible from assigned rights |
| IG-03 | P1 | AL-10 | auth | candidate | Check lease and exact protected action |
| IG-04 | P1 | AL-10 | auth | candidate | Evaluate inherited conditional denial |
| IG-05 | P1 | AL-10 | proof | candidate | Track remaining permission paths |
| IG-06 | P1 | AL-10 | auth | candidate | Separate approval and recovery domains |
| IG-07 | P1 | AL-10 | auth | integration-blocked | Bind maintenance changes to reviewed window |
| IG-08 | P1 | AL-10 | auth | integration-blocked | Verify pipeline origin and target |
| IG-09 | P1 | AL-10 | watch | candidate | Fence grants at invalidation and expiry |
| IG-10 | P1 | AL-10 | cover | integration-blocked | Observe actual denial after revocation |
| IG-11 | P1 | AL-10 | graph | candidate | Test sequential and simultaneous conflicts |
| IG-12 | P1 | AL-10 | time | candidate | Calculate rolling union of lease intervals |
| IG-13 | P1 | AL-10 | cover | integration-blocked | Hold on missing provider observations |
| IG-14 | P1 | AL-10 | tx | candidate | Reconcile uncertain broker effects |
| IG-15 | P1 | AL-10 | export | candidate | Prevent capability leakage in projections |
| IG-16 | P1 | AL-10 | agent | candidate | Keep recommendations separate from authority |
| RS-01 | P1 | AL-12 | study | candidate | Prove exhaustive outcomes on nonempty observations |
| RS-02 | P1 | AL-12 | study | candidate | Establish bounds on overlap and union |
| RS-03 | P1 | AL-12 | study | candidate | Use exact scaled comparisons with positive totals |
| RS-04 | P1 | AL-12 | study | candidate | Prove decimal interval and impossible difference cases |
| RS-05 | P1 | AL-12 | ledger | existing-unverified | Require exact subject and cohort commitments |
| RS-06 | P1 | AL-12 | study | candidate | Exhibit arithmetic agreement without replication |
| RS-07 | P1 | AL-12 | study | candidate | Enforce citation mapping and typed prerequisites |
| RS-08 | P1 | AL-12 | req | existing-unverified | Trace observer declarations to exact guarantees |
| RS-09 | P1 | AL-12 | ledger | existing-unverified | Prove attribution edges cannot supply evidence |
| LG-01 | P1 | AL-12 | ledger | candidate | Check custody predecessor and scoped role |
| LG-02 | P1 | AL-12 | study | candidate | Reject timestamp alone as execution evidence |
| LG-03 | P1 | AL-12 | export | candidate | Enforce holds and redacted exports |
| PA-01 | P1 | AL-12 | study | candidate | Require a single coherent limitation witness |
| PA-02 | P1 | AL-12 | study | candidate | Retain parent limitations and reject mosaics |
| PU-01 | P1 | AL-12 | time | candidate | Compare uncertain cutoff and use intervals |
| PU-02 | P1 | AL-12 | study | existing-unverified | Require all selected route facts beyond timing |
| PU-03 | P1 | AL-12 | study | candidate | Prevent automatic legal conclusions from a dossier |
| R-17 | P0 | AL-04, AL-14 | refund | existing-unverified | Verify payment retry comparators separately from refunds |
| QIE-GEN-033 | P1 | AL-11 | model | integration-blocked | Collision results need an external interface contract |
| QIE-GEN-034 | P1 | AL-11 | model | integration-blocked | Inquiry results need an external interface contract |
| QIE-GEN-035 | P1 | AL-11 | model | integration-blocked | Novelty and null results need an external interface contract |
