# AssuranceLean, AssuranceLib and AssuranceRuntime

The [render artifact observer](ARTIFACT-OBSERVATION.md) checks exported job completions against a trusted manifest and the consumer's file. Its three-way decision is available as `AssuranceRuntime.ArtifactObservation.evaluate`.

The [v0.15 agent proof workflow](AGENT-PROOFS.md) supports catalog discovery, instantiation, repair and checked publication. It includes a paired proof-reuse benchmark.

For the v0.14 application adapters, supported platforms, effect correspondence and complete validation command, see the [application adapter guide](ADAPTERS.md).

This implementation follows the original roadmap. It uses Lean 4.35.0 and the previously validated payment and deployment models. The earlier archived journal prototype has its own version history. The live runtime here has one public service entry point and its own database schema.

## v0.11 · Constructing proofs

Import `AssuranceLean.ProofConstruction`. A `SkillContract` supplies a prerequisite, a result guarantee and a per-effect permission. `Implements` connects those obligations to one executable skill. `assurance_decompose` introduces quantified inputs and splits a contract into guarantee and effect subgoals. `assurance_search` backtracks over local premises and lemmas registered with `@[assurance_rule]`. `assurance_prove` combines search, decomposition and basic decision procedures. The tactics construct ordinary proof terms. Bounded search can fail on valid goals.

[Implementation](AssuranceLean/ProofConstruction.lean) and [construction controls](Tests/Construction.lean).

## v0.12 · Reusing operational proofs

Import `AssuranceLib` and run `#assurance_catalog` to discover active rules. For example, with a trusted attestation and a lease applicable to the requested scope and time, `by assurance_search` constructs the scoped authority proof. The reuse test inspects the resulting proof term for the exact rule. The same search interface handles tenant isolation and recovery.

| Domain | Forward-use guarantee |
| --- | --- |
| Authorization and evidence | Combine historical trust and current applicability, associate emitted effects with their acceptance contexts, and reuse a calculation across changes to facts it never reads. |
| Isolation and information flow | Preserve other tenant cells under a keyed write and compose observation-preserving functions. |
| Transactions and recovery | Commute disjoint updates, replay idempotent transitions, preserve finalized rollout slots and characterize the complete modeled journal. |
| Compliance | Carry a domain witness for each modeled emission covered by the caller's policy. |
| Skills, specifications and decisions | Compose two skills, refine a specification with translated guarantees and effect permissions, and recover requirements from conjunctive decisions. |

The reviewed index joins each rule's elaborated type, actual direct Lean dependencies and transitive kernel axioms with its domain, operational premises and review finding. Validation rejects missing review records or extra exports. The review consists of source and premise inspection, checked proofs, counterexamples and downstream reuse tests. A domain owner supplies the meaning of compliance and the real-world adequacy of observation functions. [Review records](AssuranceLib/review.json), [library controls](Tests/Library.lean) and [proof-term reuse tests](Tests/Reuse.lean).

## v0.13 · Live evidence and authority

A service operator provisions public keys for four roles: authority publisher, request-signing service, grant issuer and CI signer. Initialization pins the trust configuration, policy version and compiled Lean gate digest. Each tenant has its own signed, increasing sequence of authority heads. A head identifies its predecessor, policy, state, validity window, grant directory, CI evidence directory and cumulative revocations. Each grant and each in-toto CI statement also carries its own role-specific DSSE signature. Artifact identity is SHA-256 over the actual bytes supplied at execution.

Applications prepare a signed request for a named tenant, worker, environment, subject, artifact, state, policy and operation. A prepared decision is advisory. Publishing a new head transactionally rechecks pending attempts indexed by a changed grant, CI record, revoked signer or revoked document. State, policy or feed-expiry changes recheck the tenant's pending attempts. The index also tracks time boundaries. Replacement evidence is reauthenticated; replacement authority cannot erase a recorded revocation. A final attempt remains historical. New evidence for a different attempt does not rewrite old receipts.

The public effect API is `execute`. Before each durable creation it samples service time under the SQLite write lock and runs the pinned, compiled Lean gate. It samples time again immediately before writing and rejects a result that crossed a validity deadline. Deployment can create one rollout request. Payment creates a charge request followed by its audit in the same transaction. Each effect records its theorem, executable hash, policy, tenant, target, evidence dependencies, head and both timestamps. A denial during the second effect rolls back the first write. Concurrent redelivery returns the persisted receipt. An identical signed authority publication is idempotent. Stale, forked and rollback updates fail. The service requires four distinct Ed25519 role keys and one canonical signature envelope per record so document revocations have stable identities. [Gate and proofs](AssuranceRuntime/Authority.lean), [adapter](runtime/authority.py) and [signature validation](runtime/documents.py).

Set up the pinned Lean toolchain, Python 3.11 or newer and Git. Run from this directory with a fresh output path:

```sh
python -m pip install -r runtime/requirements.txt
lake build
python -B validate.py ../my-validation
```

To run just the local, real-clock example:

```sh
python -B runtime/demo_live.py ../my-live-demo
```

The example starts separate CLI processes, publishes signed authority, prepares two requests, revokes the deployment grant and executes both requests. It retains the public inputs, SQLite store and receipts. It generates fresh keys whose private parts stay in the fixture producer's memory.

For an operator-provisioned store:

```sh
python -B runtime/service.py authority.db roots.json init
python -B runtime/service.py authority.db roots.json publish signed-head.json
python -B runtime/service.py authority.db roots.json prepare signed-request.json
python -B runtime/service.py authority.db roots.json execute signed-request.json artifact.bin
```

### Applicability in a deployed system

The three supported external effect boundaries are local SQLite creations of charge requests, audit records and rollout requests. Money movement, physical workload launches, additional language adapters and Triuna product integration require downstream mediation and correspondence evidence. The request signer authenticates the worker and payment flags. The service trusts the operator's bootstrap, protected executable and database, exclusive writers, clock, durability and delivery of authority updates. Revocation takes effect when the signed update commits; an expired authority head fails closed. Wall-clock expiry is checked on access and before each effect. A disconnected process cannot learn an unreceived revocation earlier than its freshness bound. Recovery from a compromised bootstrap key or restoration of the entire store to an old backup requires an independently trusted control plane.

