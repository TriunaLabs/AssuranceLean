# Gap audit after AL-15

The [original register](GAPS.md) retains its historical classifications. This review covers all 227 IDs,
including 57 Genesis entries and 18 acceptance controls. Parent milestones and subchecks overlap.
Counts measure register entries. They do not measure percentage complete.

**12 blocked, 43 bounded, 28 open, 144 partial.** No release approval. The 18 acceptance controls still need broader evidence.

* **Bounded** covers the stated behavior in the finite or synthetic scope of the [walkthrough](CONTROLS.md).
* **Partial** identifies a relevant test or implementation with outstanding acceptance work.
* **Open** lacks a direct acceptance witness. The objective remains the work item.
* **Blocked** depends on external authority, unavailable host materials or independent evaluation. Links give local context.

For the new runtime paths see the [paired tests](project/runtime/test_context.py) and
[kernel audit](project/Tests/ContextControls.lean). The register checker verifies identities and links.
Classification is an engineering assessment, not an automated proof of satisfaction.

| ID | Priority | Control from baseline | Review | Local scope | Remaining boundary |
| --- | --- | --- | --- | --- | --- |
| AL-00 | P0 | Inventory and contract binding. Record accepted revision and reviewer decision | blocked | [base](BASELINE.md) | Owner review and an accepted project contract |
| AL-01 | P0 | Evidence kernel. Generalize beyond scoped pin policies | partial | [ledger](project/runtime/test_arguments.py) | General policies, migration and new authority roots |
| AL-01.1 | P0 | Revision records. Bind producer, purpose, sensitivity and typed edges | partial | [ledger](project/runtime/test_arguments.py) | General policies, migration and new authority roots |
| AL-01.2 | P0 | Independent verdicts. Persist coverage, correspondence and separate current applicability | partial | [ledger](project/runtime/test_arguments.py) | General policies, migration and new authority roots |
| AL-01.3 | P0 | Encoding and history. Bound parsing, reject duplicate keys and quarantine collisions | partial | [ledger](project/runtime/test_arguments.py) | General policies, migration and new authority roots |
| AL-02 | P0 | Proof engine. Add common receipt and independent witness checks | partial | [proof](project/validate_countermodels.py) | Additional theories, toolchains and production symbol mappings |
| AL-02.1 | P0 | Native preflight. Distinguish unavailable tactics from false targets | partial | [proof](project/validate_countermodels.py) | Additional theories, toolchains and production symbol mappings |
| AL-02.2 | P0 | Challenge search. Replay premises and negated goal against separate oracle | partial | [proof](project/validate_countermodels.py) | Additional theories, toolchains and production symbol mappings |
| AL-02.3 | P0 | Implementation correspondence. Pin intent, symbol, build and observed effect together | partial | [proof](project/validate_countermodels.py) | Additional theories, toolchains and production symbol mappings |
| AL-02.4 | P0 | Dependency export. Stream verified transitive references and repair costs | partial | [proof](project/validate_countermodels.py) | Additional theories, toolchains and production symbol mappings |
| AL-03 | P0 | Continuous evaluation. Extend local monitor to selectors and durable jobs | partial | [watch](project/runtime/test_selective.py) | General selector completeness and distributed recovery |
| AL-03.1 | P0 | Change fences. Fence unmapped partitions and late workers | partial | [watch](project/runtime/test_selective.py) | General selector completeness and distributed recovery |
| AL-03.2 | P0 | Impact traversal. Compare old and new selector topology | partial | [watch](project/runtime/test_selective.py) | General selector completeness and distributed recovery |
| AL-03.3 | P0 | Scheduling. Persist job leases, resource ceilings and retry decisions | partial | [watch](project/runtime/test_selective.py) | General selector completeness and distributed recovery |
| AL-04 | P0 | Runtime admission. Unify scoped grants, budgets, observation and recovery | partial | [guard](project/runtime/test_guarded.py) | Enrolled external effect and independent observation |
| AL-04.1 | P0 | Atomic consumption. Bind full request and reconcile uncertain external results | partial | [guard](project/runtime/test_guarded.py) | Enrolled external effect and independent observation |
| AL-04.2 | P0 | Shared control rules. Model recovery domains and measured coverage | partial | [guard](project/runtime/test_guarded.py) | Enrolled external effect and independent observation |
| AL-04.3 | P0 | API versioning. Provide common typed admission and effect receipts | partial | [guard](project/runtime/test_guarded.py) | Enrolled external effect and independent observation |
| AL-05 | P1 | Enterprise contracts. Add reusable invariants and provider correspondence | partial | [enterprise](project/runtime/test_enterprise.py) | Broader extraction and observed deployment correspondence |
| AL-05.1 | P1 | Library. Supply checked industry rules with adverse fixtures | partial | [enterprise](project/runtime/test_enterprise.py) | Broader extraction and observed deployment correspondence |
| AL-05.2 | P1 | Infrastructure. Compare plan, observation and authorized changes | partial | [enterprise](project/runtime/test_enterprise.py) | Broader extraction and observed deployment correspondence |
| AL-05.3 | P1 | Rust. Bind extractor output to compiled symbols | partial | [enterprise](project/runtime/test_enterprise.py) | Broader extraction and observed deployment correspondence |
| AL-06 | P1 | Change assurance. Qualify analyzers and protected merge evidence | partial | [code](project/runtime/test_codeguard.py) | Protected hosted merge and measured provider coverage |
| AL-06.1 | P1 | Delta integrity. Bind immutable tree, test provenance and rule coverage | partial | [code](project/runtime/test_codeguard.py) | Protected hosted merge and measured provider coverage |
| AL-06.2 | P1 | Review surfaces. Obtain authorized IDE and CI adapters | blocked | [code](project/runtime/test_codeguard.py) | Protected hosted merge and measured provider coverage |
| AL-06.3 | P1 | Security maintenance. Track advisory revisions through deployed inventory | partial | [code](project/runtime/test_codeguard.py) | Protected hosted merge and measured provider coverage |
| AL-07 | P1 | Context protection. Establish managed resume and lineage coverage | partial | [session](project/runtime/continuation.py) | Live SHS, canonical contract acceptance and provider isolation |
| AL-07.1 | P1 | Context labels. Implement permitted transformation and sink rules | partial | [session](project/runtime/continuation.py) | Live SHS, canonical contract acceptance and provider isolation |
| AL-07.2 | P1 | Continuation. Pin accepted revision and receiver policy | partial | [session](project/runtime/continuation.py) | Live SHS, canonical contract acceptance and provider isolation |
| AL-07.3 | P1 | Skill supply. Validate skill origin, capabilities and withdrawal | partial | [session](project/runtime/continuation.py) | Verify actual source provenance, dependency closure and sandbox enforcement |
| AL-08 | P1 | Semantic egress. Define scoped acquisition and disclosure contracts | partial | [flow](project/runtime/disclosure.py) | Independent route coverage and real retention evidence |
| AL-08.1 | P1 | Composition. Accumulate recipient disclosure over windows | partial | [flow](project/runtime/disclosure.py) | Add multi-recipient linkage and rolling retention windows |
| AL-08.2 | P1 | Enforcement. Verify actual acquisition and outbound interception | partial | [flow](project/runtime/disclosure.py) | Independent route coverage and real retention evidence |
| AL-08.3 | P1 | Egress coverage. Independently observe delivery and missing routes | partial | [flow](project/runtime/disclosure.py) | Independent route coverage and real retention evidence |
| AL-09 | P1 | Model custody. Trace replica lineage, domain separation and raw access | partial | [assets](project/runtime/custody.py) | The graph assumes a complete enumerated set of access routes |
| AL-10 | P1 | Temporal privilege. Model effective assignments and revocation observations | partial | [leases](project/AssuranceRuntime/Custody.lean) | Provider-specific rights, revocation and independent observations |
| AL-10.1 | P1 | Native scopes. Preserve conditional deny and unknown decisions | partial | [leases](project/AssuranceRuntime/Custody.lean) | Provider-specific rights, revocation and independent observations |
| AL-10.2 | P1 | Lease composition. Check cumulative and sequential conflicts | partial | [leases](project/AssuranceRuntime/Custody.lean) | Provider-specific rights, revocation and independent observations |
| AL-10.3 | P1 | Connector pilot. Obtain scoped approved integration fixtures | blocked | [leases](project/AssuranceRuntime/Custody.lean) | Provider-specific rights, revocation and independent observations |
| AL-11 | mixed | Reasoning and transfer. Reproduce inherited experiments in this checkout | partial | [probe](project/runtime/inquiry.py) | Longitudinal controls on independent worlds and sources |
| AL-11.1 | mixed | Reasoning. Separate challenge, model error and uncertainty | partial | [probe](project/runtime/inquiry.py) | Formal schemas and calibrated questions cover a finite Boolean family |
| AL-11.2 | mixed | Curricula. Replay inherited lemmas with withheld exercises | partial | [lesson](project/AssuranceLean/Curriculum.lean) | Recover inherited experiments and measure transfer across independent worlds |
| AL-11.3 | mixed | Method transfer. Recheck mapping and changed empirical scope | partial | [inherit](project/Tests/SemanticTransfer.lean) | Replay teaching transfer with independent withheld scopes |
| AL-11.4 | mixed | Actions. Certify generated moves and publication separately | open | — | No direct acceptance witness |
| AL-11.5 | mixed | Perturbations. Freeze independent comparative protocol | open | — | No direct acceptance witness |
| AL-12 | P1 | Evidence profiles. Complete profile-specific obligations and benchmark replay | partial | [study](project/runtime/profiles.py) | Source mapping, wider estimators and independent replication |
| AL-12.1 | P1 | Research. Bind individual citations, arithmetic and cohort mapping | partial | [study](project/runtime/profiles.py) | 174 development targets replayed locally. External paper validation remains open |
| AL-12.2 | P1 | Legal and patent. Check custody, claim charts and route-specific evidence | partial | [study](project/runtime/profiles.py) | Source mapping, wider estimators and independent replication |
| AL-13 | P1 | Assurance views. Obtain current interface and verify authorized projections | blocked | [view](project/studio.py) | Current Studio and Unit integration, browser and accessibility checks |
| AL-14 | P2 | Domain examples. Exercise reusable vertical profiles | partial | [demo](project/runtime/test_context.py) | Independent workflow and virtual trace captures |
| AL-14.1 | P2 | Document workflow. Add synthetic multi-stage processing checks | partial | [demo](project/runtime/test_context.py) | Seven checks reach a staged inbox. Original workflow parity remains open |
| AL-14.2 | P2 | Virtual robotics. Bind numerical bounds to simulation traces | partial | [demo](project/runtime/test_context.py) | Synthetic traces only. Obtain authorized matched avatar captures |
| AL-14.3 | P2 | Other fixtures. Reconcile payment comparator and cross-profile examples | partial | [demo](project/runtime/test_context.py) | Independent workflow and virtual trace captures |
| AL-15 | P0 | Release evidence. Measure recovery, coverage and resource use across slices | partial | [measure](project/validate_context.py) | Resource, scale, recovery and workload qualification |
| AL-GEN-001 | P0 | Expose propositional witness API and independent entailment check | bounded | [probe](project/runtime/inquiry.py) | Longitudinal controls on independent worlds and sources |
| AL-GEN-002 | P0 | Check tactic prerequisites per theorem | partial | [proof](project/validate_countermodels.py) | Run missing-tactic recovery and reschedule dependent jobs automatically |
| AL-GEN-003 | P0 | Schedule changed proofs by recorded dependency | partial | [watch](project/runtime/test_selective.py) | General selector completeness and distributed recovery |
| AL-GEN-004 | P0 | Track empirical fit independently of proof status | partial | [probe](project/runtime/inquiry.py) | Longitudinal controls on independent worlds and sources |
| AL-GEN-005 | P1 | Register competing hypotheses and falsifiers | partial | [probe](project/runtime/inquiry.py) | Longitudinal controls on independent worlds and sources |
| AL-GEN-006 | P1 | Distinguish observation noise from structural disagreement | partial | [probe](project/runtime/inquiry.py) | Longitudinal controls on independent worlds and sources |
| AL-GEN-007 | P1 | Queue unanswered evidence questions | partial | [probe](project/runtime/inquiry.py) | Longitudinal controls on independent worlds and sources |
| AL-GEN-008 | P1 | Scope reviewer guidance without granting authority | partial | [probe](project/runtime/inquiry.py) | Longitudinal controls on independent worlds and sources |
| AL-GEN-009 | P1 | Derive exercise coverage by skill | open | — | No direct acceptance witness |
| AL-GEN-010 | P1 | Prove transfers under explicit scope embeddings | partial | [inherit](project/Tests/SemanticTransfer.lean) | Receiving proof dependencies and withheld exercises |
| AL-GEN-011 | P2 | Measure repair with reused lemmas removed | open | — | No direct acceptance witness |
| AL-GEN-012 | P0 | Authenticate continuation across sessions | partial | [session](project/runtime/continuation.py) | Live SHS, canonical contract acceptance and provider isolation |
| AL-GEN-013 | P0 | Pin revisioned learning units and test fidelity | partial | [capsule](project/runtime/curriculum_replay.py) | Finite reuse only. Composition and independently measured transfer remain open |
| AL-GEN-014 | P0 | Check proposed targets against modeled objectives | partial | [capsule](project/runtime/curriculum_replay.py) | Check model correspondence, novelty and empirical value for new targets |
| AL-GEN-015 | P0 | Account for bounded investigation resources | partial | [probe](project/runtime/inquiry.py) | Longitudinal controls on independent worlds and sources |
| AL-GEN-016 | P0 | Verify composed exercise transfer | partial | [capsule](project/runtime/curriculum_replay.py) | Finite reuse only. Composition and independently measured transfer remain open |
| AL-GEN-017 | P0 | Replay proof applicability after model drift | partial | [inherit](project/Tests/SemanticTransfer.lean) | Receiving proof dependencies and withheld exercises |
| AL-GEN-018 | P0 | Commit falsification tests before observing answers | bounded | [probe](project/runtime/inquiry.py) | Longitudinal controls on independent worlds and sources |
| AL-GEN-019 | P0 | Retain deferred questions across method changes | partial | [probe](project/runtime/inquiry.py) | Longitudinal controls on independent worlds and sources |
| AL-GEN-020 | P0 | Require evidence for method changes and lineage | partial | [capsule](project/runtime/curriculum_replay.py) | Demonstrate evidence-gated method evolution on independent withheld domains |
| AL-GEN-021 | P0 | Recheck repaired reasoning against revised knowledge | partial | [watch](project/runtime/test_selective.py) | General selector completeness and distributed recovery |
| AL-GEN-022 | P0 | Track corrective feedback across learner revisions | partial | [probe](project/runtime/inquiry.py) | Longitudinal controls on independent worlds and sources |
| AL-GEN-023 | P0 | Gate generated conjectures and new proof patterns | partial | [capsule](project/runtime/curriculum_replay.py) | Check new typed transforms and learner-authored schemas outside the fixed grammar |
| AL-GEN-024 | P1 | Check cross-domain state-machine assumptions | partial | [inherit](project/Tests/SemanticTransfer.lean) | Receiving proof dependencies and withheld exercises |
| AL-GEN-025 | P1 | Schedule inquiry under lineage invalidation | partial | [probe](project/runtime/inquiry.py) | Longitudinal controls on independent worlds and sources |
| AL-GEN-026 | P1 | Replay invention history under changed scope | open | — | No direct acceptance witness |
| AL-GEN-027 | P1 | Check identifiability after executable reuse | partial | [inherit](project/Tests/SemanticTransfer.lean) | Receiving proof dependencies and withheld exercises |
| AL-GEN-028 | P1 | Separate unique candidate from observed coverage | bounded | [lesson](project/AssuranceLean/Curriculum.lean) | Larger catalogs and inherited experiment parity |
| AL-GEN-029 | P1 | Require target agreement beyond internal proof | partial | [probe](project/runtime/inquiry.py) | Longitudinal controls on independent worlds and sources |
| AL-GEN-030 | P1 | Record why guidance is retained or rejected | partial | [probe](project/runtime/inquiry.py) | Longitudinal controls on independent worlds and sources |
| AL-GEN-031 | P1 | Retain unexplored predictor alternatives | partial | [probe](project/runtime/inquiry.py) | Longitudinal controls on independent worlds and sources |
| AL-GEN-032 | P1 | Bind superseded rationale to replacement proof | open | — | No direct acceptance witness |
| AL-GEN-033 | P1 | Distinguish justified retention from correction | partial | [probe](project/runtime/inquiry.py) | Longitudinal controls on independent worlds and sources |
| AL-GEN-034 | P1 | Separate qualification from exhaustive alternatives | partial | [probe](project/runtime/inquiry.py) | Longitudinal controls on independent worlds and sources |
| AL-GEN-035 | P1 | Check predictions made before actions | partial | [probe](project/runtime/inquiry.py) | Longitudinal controls on independent worlds and sources |
| AL-GEN-036 | P1 | Distinguish absent plan from violated commitment | partial | [probe](project/runtime/inquiry.py) | Longitudinal controls on independent worlds and sources |
| AL-GEN-037 | P1 | Recheck affected choices at constraint boundaries | open | — | No direct acceptance witness |
| AL-GEN-038 | P1 | Reconstruct sufficient evidence after reset | partial | [probe](project/runtime/inquiry.py) | Longitudinal controls on independent worlds and sources |
| AL-GEN-039 | P1 | Isolate world and edition when dependencies change | partial | [ledger](project/runtime/test_arguments.py) | General policies, migration and new authority roots |
| AL-GEN-040 | P1 | Detect changed grounds for an unchanged answer | partial | [watch](project/runtime/test_selective.py) | General selector completeness and distributed recovery |
| AL-GEN-041 | P1 | Produce loss witnesses for reduced handoffs | partial | [session](project/runtime/continuation.py) | Live SHS, canonical contract acceptance and provider isolation |
| AL-GEN-042 | P1 | Separate uniqueness from example agreement | bounded | [lesson](project/AssuranceLean/Curriculum.lean) | Larger catalogs and inherited experiment parity |
| AL-GEN-043 | P1 | Prove rule translation after evidence removal | open | — | No direct acceptance witness |
| AL-GEN-044 | P1 | Check all reachable terminal states | open | — | No direct acceptance witness |
| AL-GEN-045 | P1 | Re-evaluate world conclusions after withdrawal | partial | [probe](project/runtime/inquiry.py) | Longitudinal controls on independent worlds and sources |
| AL-GEN-046 | P1 | Prove merged memory preserves future responses | open | — | No direct acceptance witness |
| AL-GEN-047 | P1 | Check intermediate moves and atomic publication | open | — | No direct acceptance witness |
| AL-GEN-048 | P1 | Prove lower bounds for distinguishing probes | partial | [lesson](project/AssuranceLean/Curriculum.lean) | Larger catalogs and inherited experiment parity |
| AL-GEN-049 | P1 | Derive and certify a transition catalogue | open | — | No direct acceptance witness |
| AL-GEN-050 | P1 | Verify taught operation at receiving adapter | partial | [inherit](project/Tests/SemanticTransfer.lean) | Receiving proof dependencies and withheld exercises |
| AL-GEN-051 | P1 | Prove completeness of reachability bounds | open | — | No direct acceptance witness |
| AL-GEN-052 | P0/P1 | Port survivor and shortest lesson checks | bounded | [lesson](project/AssuranceLean/Curriculum.lean) | Larger catalogs and inherited experiment parity |
| AL-GEN-053 | P0/P1 | Port unique decoding and minimal exam checks | bounded | [lesson](project/AssuranceLean/Curriculum.lean) | Larger catalogs and inherited experiment parity |
| AL-GEN-054 | P1 | Verify overlay isolation and unchanged inputs | partial | [probe](project/runtime/inquiry.py) | Longitudinal controls on independent worlds and sources |
| AL-GEN-055 | P1 | Validate bounded novelty under equal controls | open | — | No direct acceptance witness |
| AL-GEN-056 | P1 | Certify probe partitions and survivor counts | partial | [probe](project/runtime/inquiry.py) | Longitudinal controls on independent worlds and sources |
| AL-GEN-057 | P1 | Require preregistration and independent causal controls | blocked | [probe](project/runtime/inquiry.py) | Longitudinal controls on independent worlds and sources |
| AC-01 | P0 | Reject mismatched identity and replay exact history across schemas | partial | [ledger](project/runtime/test_arguments.py) | Cross-version schema migrations and identity reuse |
| AC-02 | P0 | Evaluate complete alternative arguments and defeated negative reads | partial | [ledger](project/runtime/test_arguments.py) | Expanded negative reads and alternative dependency topology |
| AC-03 | P0 | Bind environment, dependencies, mutation and diagnostic controls | partial | [proof](project/validate_countermodels.py) | Additional tactic, environment and mutation combinations |
| AC-04 | P0 | Deny model mismatch while retaining theorem | partial | [proof](project/validate_countermodels.py) | More implementation mappings and changed deployment evidence |
| AC-05 | P0 | Compare selective and full recomputation after topology changes | partial | [watch](project/runtime/test_selective.py) | Arbitrary topology changes beyond the finite selector corpus |
| AC-06 | P0 | Preserve pending ranges across restart and fence stale workers | partial | [watch](project/runtime/test_selective.py) | Multi-host workers, snapshot loss and lease partitions |
| AC-07 | P0 | Check consumption, budget, crash recovery and unmanaged paths | partial | [guard](project/runtime/test_guarded.py) | External idempotency and partial effect observation |
| AC-08 | P0 | Validate countermodels and limit claims to searched domain | partial | [proof](project/validate_countermodels.py) | Broader typed fragments and resource exhaustion campaigns |
| AC-09 | mixed | Prevent untrusted input from changing authority | partial | [session](project/runtime/continuation.py) | Independent mapping of untrusted native and tool outputs |
| AC-10 | mixed | Replay inherited reasoning controls on held-out worlds | partial | [probe](project/runtime/inquiry.py) | Reproduce inherited Genesis experiments with withheld domains |
| AC-11 | P1 | Verify protected merge and qualified coverage | partial | [code](project/runtime/test_codeguard.py) | Hosted branch protection and independent analyzer qualification |
| AC-12 | P1 | Replay restricted continuation at authorized receiver | partial | [session](project/runtime/continuation.py) | Actual receiver and skill enforcement across provider boundaries |
| AC-13 | P1 | Check acquisition, dispatch and composite disclosure | partial | [flow](project/runtime/disclosure.py) | Observe nonlocal acquisition, bypass and partial delivery |
| AC-14 | P1 | Verify replica custody and reachability | partial | [assets](project/runtime/custody.py) | Measure independent controls and coverage of real asset routes |
| AC-15 | P1 | Observe scoped effective privilege and revocation | partial | [leases](project/AssuranceRuntime/Custody.lean) | Observe native revocation and residual effective paths |
| AC-16 | P1 | Independently check research and legal packets | partial | [chart](project/AssuranceLean/Profiles.lean) | External source, trusted custody and interpretation review |
| AC-17 | P1 | Verify accessible current views and stale warnings | blocked | [view](project/studio.py) | Obtain current four-mode host and run keyboard and mobile tests |
| AC-18 | P0 | Measure performance, errors and recovery on declared workloads | partial | [measure](project/validate_context.py) | Measure tails, failures and recovery under representative concurrency |
| K-01 | P0 | Bind every group to a checked argument instance | partial | [ledger](project/runtime/test_arguments.py) | General policies, migration and new authority roots |
| K-02 | P0 | Preserve independent routes and enforce applicable vetoes | bounded | [ledger](project/runtime/test_arguments.py) | General policies, migration and new authority roots |
| K-03 | P0 | Prove grounding beyond host cycle rejection | partial | [ledger](project/runtime/test_arguments.py) | General policies, migration and new authority roots |
| K-04 | P0 | Extend noninterference to complete selector registration | partial | [watch](project/runtime/test_selective.py) | General selector completeness and distributed recovery |
| K-05 | P0 | Prove incremental equality over finite grounded policies | partial | [watch](project/runtime/test_selective.py) | General selector completeness and distributed recovery |
| K-06 | P0 | Verify premise satisfaction and countermodel scope | bounded | [proof](project/validate_countermodels.py) | Additional theories, toolchains and production symbol mappings |
| K-07 | P0 | Check exact stale grants, principal and deadlines jointly | partial | [guard](project/runtime/test_guarded.py) | Enrolled external effect and independent observation |
| K-08 | P0 | Extend prefix theorem to stored decision and migration replay | partial | [ledger](project/runtime/test_arguments.py) | General policies, migration and new authority roots |
| CG-I01 | P1 | Bind resume grant to exact lineage | bounded | [session](project/runtime/continuation.py) | Live SHS, canonical contract acceptance and provider isolation |
| CG-I02 | P1 | Preserve restrictions through each transform | bounded | [session](project/runtime/continuation.py) | Live SHS, canonical contract acceptance and provider isolation |
| CG-I03 | P1 | Exclude protected bytes from declared sinks | partial | [session](project/runtime/continuation.py) | Live SHS, canonical contract acceptance and provider isolation |
| CG-I04 | P1 | Bind observed operation to consumed grant | partial | [session](project/runtime/continuation.py) | Live SHS, canonical contract acceptance and provider isolation |
| CG-I05 | P1 | Fence dispatch after rewind and cache reuse | partial | [session](project/runtime/continuation.py) | Live SHS, canonical contract acceptance and provider isolation |
| CG-I06 | P1 | Reject incomplete lineage under bounded parsing | partial | [session](project/runtime/continuation.py) | Live SHS, canonical contract acceptance and provider isolation |
| CG-I07 | P1 | Require authorized contract patch flow | open | — | No direct acceptance witness |
| CG-I08 | P1 | Hold when receiver context is incomplete | bounded | [session](project/runtime/continuation.py) | Live SHS, canonical contract acceptance and provider isolation |
| CG-I09 | P1 | Reject signed but unauthorized context | bounded | [session](project/runtime/continuation.py) | Live SHS, canonical contract acceptance and provider isolation |
| CG-I10 | P1 | Display separate current and historical state | partial | [view](project/studio.py) | Current Studio and Unit integration, browser and accessibility checks |
| CG-I11 | P1 | Fence conflicting imports atomically | bounded | [session](project/runtime/continuation.py) | Live SHS, canonical contract acceptance and provider isolation |
| CG-I12 | P1 | Check isolated object and cache access | open | — | No direct acceptance witness |
| SEA-I01 | P1 | Gate source reads before acquisition | bounded | [flow](project/runtime/disclosure.py) | Independent route coverage and real retention evidence |
| SEA-I02 | P1 | Bind allow to actual outgoing bytes and recipient | bounded | [flow](project/runtime/disclosure.py) | Independent route coverage and real retention evidence |
| SEA-I03 | P1 | Preserve labels across transformations | partial | [flow](project/runtime/disclosure.py) | Independent route coverage and real retention evidence |
| SEA-I04 | P1 | Hold on unknown parents and labels | partial | [flow](project/runtime/disclosure.py) | Independent route coverage and real retention evidence |
| SEA-I05 | P1 | Serialize composite disclosure accounting | bounded | [flow](project/runtime/disclosure.py) | Independent route coverage and real retention evidence |
| SEA-I06 | P1 | Fence dispatch on generation change | bounded | [flow](project/runtime/disclosure.py) | Independent route coverage and real retention evidence |
| SEA-I07 | P1 | Reject authority copied across recipients | bounded | [flow](project/runtime/disclosure.py) | Independent route coverage and real retention evidence |
| SEA-I08 | P1 | Limit telemetry to permitted fields | bounded | [flow](project/runtime/disclosure.py) | Independent route coverage and real retention evidence |
| SEA-I09 | P1 | Distinguish proposal, send, receipt and retention | partial | [flow](project/runtime/disclosure.py) | Independent route coverage and real retention evidence |
| SEA-I10 | P1 | Compare egress cache to independent oracle | open | — | No direct acceptance witness |
| SEA-I11 | P1 | Report unobserved routes explicitly | partial | [flow](project/runtime/disclosure.py) | Independent route coverage and real retention evidence |
| SEA-I12 | P1 | Invalidate active use and retain history | partial | [flow](project/runtime/disclosure.py) | Independent route coverage and real retention evidence |
| SEA-I13 | P1 | Limit parsing and processing cost | partial | [flow](project/runtime/disclosure.py) | Independent route coverage and real retention evidence |
| SEA-I14 | P1 | Prove denial prevents broker dispatch | partial | [flow](project/runtime/disclosure.py) | Independent route coverage and real retention evidence |
| SEA-T01 | P1 | Check request semantics before transfer | bounded | [flow](project/runtime/disclosure.py) | Independent route coverage and real retention evidence |
| SEA-T02 | P1 | Observe zero denied reads | bounded | [flow](project/runtime/disclosure.py) | Independent route coverage and real retention evidence |
| SEA-T03 | P1 | Propagate source labels through derived content | partial | [flow](project/runtime/disclosure.py) | Independent route coverage and real retention evidence |
| SEA-T04 | P1 | Aggregate linked disclosures by window | bounded | [flow](project/runtime/disclosure.py) | Independent route coverage and real retention evidence |
| SEA-T05 | P1 | Recheck redirected recipients and fields | bounded | [flow](project/runtime/disclosure.py) | Independent route coverage and real retention evidence |
| SEA-T06 | P1 | Measure bypass routes independently | blocked | [flow](project/runtime/disclosure.py) | Independent route coverage and real retention evidence |
| SEA-T07 | P1 | Revoke cached permits after changes | bounded | [flow](project/runtime/disclosure.py) | Independent route coverage and real retention evidence |
| SEA-T08 | P1 | Test telemetry for reusable secrets | open | — | No direct acceptance witness |
| SEA-T09 | P1 | Refuse unauthenticated provenance | partial | [flow](project/runtime/disclosure.py) | Independent route coverage and real retention evidence |
| SEA-T10 | P1 | Bound ambiguous or oversized inputs | partial | [flow](project/runtime/disclosure.py) | Independent route coverage and real retention evidence |
| SEA-T11 | P1 | Reconcile partial transmission before retry | partial | [flow](project/runtime/disclosure.py) | Independent route coverage and real retention evidence |
| SEA-T12 | P1 | Verify permitted downstream uses | open | — | No direct acceptance witness |
| SEA-T13 | P1 | Gate model and tool outputs | open | — | No direct acceptance witness |
| SEA-T14 | P1 | Isolate telemetry identifiers by purpose | open | — | No direct acceptance witness |
| SEA-T15 | P1 | Measure classification errors independently | open | — | No direct acceptance witness |
| MG-01 | P1 | Track replicas under current labels | partial | [assets](project/runtime/custody.py) | Verified replica inventory and live destination enforcement |
| MG-02 | P1 | Verify destination controls for asset class | partial | [assets](project/runtime/custody.py) | Verified replica inventory and live destination enforcement |
| MG-03 | P1 | Separate inference from raw access | bounded | [assets](project/runtime/custody.py) | Verified replica inventory and live destination enforcement |
| MG-04 | P1 | Check transfer limits and independent approval | partial | [assets](project/runtime/custody.py) | Verified replica inventory and live destination enforcement |
| MG-05 | P1 | Prevent tenant or model privilege escalation | partial | [assets](project/runtime/custody.py) | Verified replica inventory and live destination enforcement |
| MG-06 | P1 | Propagate asset restrictions to derivatives | open | — | No direct acceptance witness |
| MG-07 | P1 | Verify bounded single-domain compromise model | bounded | [assets](project/runtime/custody.py) | Verified replica inventory and live destination enforcement |
| MG-08 | P1 | Invalidate dependent asset grants synchronously | partial | [assets](project/runtime/custody.py) | Verified replica inventory and live destination enforcement |
| MG-09 | P1 | Bind asset signer policy to exact manifest | open | — | No direct acceptance witness |
| MG-10 | P1 | Require fresh independent asset observations | blocked | [assets](project/runtime/custody.py) | Verified replica inventory and live destination enforcement |
| MG-11 | P1 | Redact asset credentials from projections | partial | [assets](project/runtime/custody.py) | Verified replica inventory and live destination enforcement |
| MG-12 | P1 | Reconcile uncertain asset operations | open | — | No direct acceptance witness |
| IG-01 | P1 | Require explicit tenant mappings | partial | [assets](project/runtime/custody.py) | Verified replica inventory and live destination enforcement |
| IG-02 | P1 | Distinguish eligible from assigned rights | bounded | [assets](project/runtime/custody.py) | Verified replica inventory and live destination enforcement |
| IG-03 | P1 | Check lease and exact protected action | partial | [assets](project/runtime/custody.py) | Verified replica inventory and live destination enforcement |
| IG-04 | P1 | Evaluate inherited conditional denial | bounded | [assets](project/runtime/custody.py) | Verified replica inventory and live destination enforcement |
| IG-05 | P1 | Track remaining permission paths | bounded | [assets](project/runtime/custody.py) | Verified replica inventory and live destination enforcement |
| IG-06 | P1 | Separate approval and recovery domains | partial | [assets](project/runtime/custody.py) | Verified replica inventory and live destination enforcement |
| IG-07 | P1 | Bind maintenance changes to reviewed window | open | — | No direct acceptance witness |
| IG-08 | P1 | Verify pipeline origin and target | open | — | No direct acceptance witness |
| IG-09 | P1 | Fence grants at invalidation and expiry | partial | [assets](project/runtime/custody.py) | Verified replica inventory and live destination enforcement |
| IG-10 | P1 | Observe actual denial after revocation | blocked | [assets](project/runtime/custody.py) | Verified replica inventory and live destination enforcement |
| IG-11 | P1 | Test sequential and simultaneous conflicts | bounded | [leases](project/AssuranceRuntime/Custody.lean) | Provider-specific rights, revocation and independent observations |
| IG-12 | P1 | Calculate rolling union of lease intervals | bounded | [leases](project/AssuranceRuntime/Custody.lean) | Provider-specific rights, revocation and independent observations |
| IG-13 | P1 | Hold on missing provider observations | bounded | [assets](project/runtime/custody.py) | Verified replica inventory and live destination enforcement |
| IG-14 | P1 | Reconcile uncertain broker effects | open | — | No direct acceptance witness |
| IG-15 | P1 | Prevent capability leakage in projections | partial | [assets](project/runtime/custody.py) | Verified replica inventory and live destination enforcement |
| IG-16 | P1 | Keep recommendations separate from authority | bounded | [assets](project/runtime/custody.py) | Verified replica inventory and live destination enforcement |
| RS-01 | P1 | Prove exhaustive outcomes on nonempty observations | bounded | [research](project/AssuranceLean/EvidenceProfiles.lean) | Reviewed inputs, boundary evidence and real source correspondence |
| RS-02 | P1 | Establish bounds on overlap and union | bounded | [study](project/runtime/profiles.py) | Source mapping, wider estimators and independent replication |
| RS-03 | P1 | Use exact scaled comparisons with positive totals | partial | [study](project/runtime/profiles.py) | Add per-thousand scaling and qualify display rounding |
| RS-04 | P1 | Prove decimal interval and impossible difference cases | partial | [research](project/AssuranceLean/EvidenceProfiles.lean) | Bind decimal scale to parsed source precision and estimator |
| RS-05 | P1 | Require exact subject and cohort commitments | partial | [study](project/runtime/profiles.py) | Exact cohort and run checked on the structured path. Verify real cohort membership at acquisition |
| RS-06 | P1 | Exhibit arithmetic agreement without replication | bounded | [research](project/AssuranceLean/EvidenceProfiles.lean) | Equal typed calculations allow distinct replication records. Authenticate independent replication separately |
| RS-07 | P1 | Enforce citation mapping and typed prerequisites | partial | [completeness](project/AssuranceLean/Completeness.lean) | Six roles checked against the study target. Verify external citations and freshness at point of use |
| RS-08 | P1 | Trace observer declarations to exact guarantees | partial | [research](project/AssuranceLean/EvidenceProfiles.lean) | Expand exact observer trace to a full external premises ledger |
| RS-09 | P1 | Prove attribution edges cannot supply evidence | partial | [research](project/AssuranceLean/EvidenceProfiles.lean) | Full graph reachability and independent impact traversal |
| LG-01 | P1 | Check custody predecessor and scoped role | bounded | [study](project/runtime/profiles.py) | Source mapping, wider estimators and independent replication |
| LG-02 | P1 | Reject timestamp alone as execution evidence | bounded | [research](project/AssuranceLean/EvidenceProfiles.lean) | Reviewed inputs, boundary evidence and real source correspondence |
| LG-03 | P1 | Enforce holds and redacted exports | partial | [study](project/runtime/profiles.py) | Source mapping, wider estimators and independent replication |
| PA-01 | P1 | Require a single coherent limitation witness | partial | [chart](project/AssuranceLean/Profiles.lean) | Reviewed mappings, custody attestation and human disposition |
| PA-02 | P1 | Retain parent limitations and reject mosaics | bounded | [chart](project/AssuranceLean/Profiles.lean) | Reviewed mappings, custody attestation and human disposition |
| PU-01 | P1 | Compare uncertain cutoff and use intervals | bounded | [research](project/AssuranceLean/EvidenceProfiles.lean) | Reviewed inputs, boundary evidence and real source correspondence |
| PU-02 | P1 | Require all selected route facts beyond timing | bounded | [completeness](project/AssuranceLean/Completeness.lean) | Seven roles checked against one use target. Authenticate upstream exhibits and observer independence |
| PU-03 | P1 | Prevent automatic legal conclusions from a dossier | bounded | [study](project/runtime/profiles.py) | Source mapping, wider estimators and independent replication |
| R-17 | P0 | Verify payment retry comparators separately from refunds | bounded | [payment](project/runtime/profiles.py) | Only local intent staging. External authorization and settlement remain open |
| QIE-GEN-033 | P1 | Collision results need an external interface contract | blocked | [probe](project/runtime/inquiry.py) | Draft schema only. No qualified external exchange |
| QIE-GEN-034 | P1 | Inquiry results need an external interface contract | blocked | [probe](project/runtime/inquiry.py) | Draft schema only. No qualified external exchange |
| QIE-GEN-035 | P1 | Novelty and null results need an external interface contract | blocked | [probe](project/runtime/inquiry.py) | Draft schema only. No qualified external exchange |
