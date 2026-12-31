# AL-05 · Enterprise invariants, deployment drift and Rust

A worker reserves the right to stage a review packet. The planned network boundary is private. A separate observer finds it public, then reports that it has been restored. Can the worker still use the reservation?

**The old reservation stays fenced.** The changed observation affects the runtime comparison and staging decision. The approved design, Rust correspondence and measured cases remain reusable. After restoration, staging needs a new grant. A continuous refresh of identical evidence leaves the original reservation usable.

| Synthetic profile | Review objective | Plan fixture | Managed effect |
| --- | --- | --- | --- |
| Research | `conditional-statement-review@1` | Terraform JSON | One redacted packet in the research review inbox |
| Prior commercial use | `counsel-packet-review@1` | OpenTofu JSON | One redacted packet in the counsel review inbox |

Both examples exercise the [AL-04 guard](GUARDED-EXECUTION.md) against a signed evidence ledger and an independently populated SQLite provider fixture. They cannot authorize publication, a legal conclusion or an infrastructure change.

## Reproduce

Use this revision of main and the [preview prerequisites](../REPRODUCE.md), plus Cargo and rustc with Rust 2021 support. Run from the repository root. Choose fresh output directories.

```sh
python -B project/validate_countermodels.py validation/countermodels
python -B project/validate_enterprise.py validation/enterprise --source validation/countermodels
```

Inspect `validation/enterprise/comparison.json` for each claim, action graph, drift report, stale reservation, effect count, test mapping and build pins. `validation.json` records the kernel checks and comparison counts. The regular preview runs the guarded replay first, including concurrent SQLite writers, rollback, restart, lost replies and duplicate attempts.

## What the proofs cover

[Enterprise.lean](AssuranceLib/Enterprise.lean) models one durable account per tenant and logical operation. A commit spends a positive amount, increments the effect and audit counters together and enters the uncertain state. Only correlated evidence can resolve that state. A compensation after confirmed absence restores the balance, adds an audit entry and preserves the original effect. A consumed key never becomes available again, even after its lease expires.

| Obligation | Lean result | Adverse exercise |
| --- | --- | --- |
| Authorization and tenant isolation | `atomic`, `isolated`, `fenced` | Different tenant or writer, old writer epoch, expired lease |
| Accounting and audit | `conservation`, `logged` | Zero cost, insufficient credits, maximum input |
| Retries and ordering | `durable`, `no_reopen`, `credit_order` | Unconfirmed receipt, repeated commit, early compensation |
| Transaction isolation | `one_winner`, `independent_keys` | Two serialized contenders, disjoint account writes |
| Measurement and dependency coverage | `denominator`, `complete`, `selective` | Omitted or rejected cases, all 512 deployment gate combinations, changes to each pinned input |

These results assume a durable operation identity, serialized updates for a shared account, truthful input bindings and accurate correlation. An epoch represents the current writer lease. The model does not establish consensus between disconnected replicas. Disjoint writes commute only for independent cells. The credit model is a reference application. The production of a local review packet still uses AL-04 request and byte budgets, with permanent operation and nonce tombstones. No automatic reversal of a real effect is supported.

## From design to a current decision

1. A protected policy pins the exact signed review, including tenant, objective, writer inventory, dependency graph, intended resources, measurement and approved build and plan fingerprints.
2. [The reader](runtime/enterprise.py) parses a bounded subset of [Terraform](https://developer.hashicorp.com/terraform/internals/json-format) and [OpenTofu](https://opentofu.org/docs/internals/json-format/) JSON exports. The fixtures use a single root module with managed resources, exact address references and no provisioners. The accepted actions are no-op, create and update. Unknown values, unsupported dependencies, delete or replace, untracked resources, missing coverage and drift block eligibility.
3. An observer with a distinct signing key reads a separate store. It signs the inventory and state digest with a scope, prior cursor and expiry. The tests change the observed security group without touching the plan. A plan alone cannot establish a runtime match.
4. A change to a pinned input invalidates its dependent uses. The compiled Lean result is compared with full recomputation. An enterprise-enabled guard starts closed and checks the latest assessment and lease during reservation and dispatch. An accepted refresh or a failure is serialized with the guard journal. The read-only `query` requires an authenticated guard and exact current cursor.
5. A restored match allows new proposals. The earlier authorizations cannot be reused. The guard rechecks local source and executable fingerprints. Provider drift between observations remains unknown until a new report arrives or the existing lease expires.

The standalone [read-only CI command](runtime/check_plan.py) takes a plan path, a canonical bundle path, `--policy-digest` and `--tick`. It exits zero only on an eligible assessment. [The CLI test](runtime/test_enterprise.py) constructs the bundle with protected policy, signed review, signed observation, captured digests and measurement. Supply the policy digest and clock independently of the candidate. The trusted host must capture the actual working tree, provider version, schema, lock, compiler, features, configuration and binary. No Terraform, OpenTofu, MCP server or live cloud account is required. The reader has no apply or provider-write command.

## Rust correspondence and measurement integrity

The [crate metadata](rust/review-cell/Cargo.toml) binds a [Rust function](rust/review-cell/src/main.rs) to its contract, theorem and supported subset. [Rust.lean](AssuranceLean/Rust.lean) proves the alternative branch structure agrees with the reference transition for all modeled inputs. The compiled Rust function is tested separately. It admits bounded unsigned inputs, uses wider arithmetic and implements a single sequential step.

For each profile the [independent evaluator](runtime/enterprise_benchmark.py) compares 5 starting states × 4 commands × 64 combinations of six controls plus four cost boundaries. Each of the 1,284 cases has an immutable input and expected output. Checks require reachable changes and refusals. Missing and rejected observations stay in the denominator. The [baseline](enterprise-baseline.json) fixes the measurement definitions and source digests. Validation fails on changes instead of updating the baseline. Review intent changes separately and protect this file, the reviewed crate inventory and the validation runner outside candidate control.

The Rust build runs offline and locked. The reviewed source inventory excludes added build scripts, generated targets, custom macros, unsafe/FFI integrations, multithreaded code and external effects. The selected fixture uses standard library I/O. A changed compiler, lock, configuration, feature set, source or artifact needs renewed correspondence. No compiler correctness proof or automatic Rust translation is claimed. Signed Verus and Creusot report metadata can be imported as conditional evidence. The tests use synthetic reports. Neither checker ran and neither can grant execution.

## Scope

The checked examples cover AL-05.1–3 for this review workflow. Provider acquisition, human approval of changed intent, operational key custody and coverage outside the observed writer inventory remain external responsibilities. The examples use generated test keys, synthetic provider exports and separate local stores. Broad provider schemas, a live MCP transport, distributed recovery protocols, a Bend optimizer backend and native external-proof replay remain outside this implementation.
