# v0.14 application adapters

This release connects the v0.13 signed authority service to two local applications. A payment posts an integer transfer in an append-only ledger and appends its audit. A deployment publishes an immutable static route on an operator-run loopback HTTP server. Each application has two independently authored adapters.

| Adapter | Material supplied by the application | Observed effect and abstraction |
| --- | --- | --- |
| C# | A signed artifact digest binds the transfer parameters and the SHA-256 of the installed C# executable. The compiled program opens a private SQLite database through the native Windows SQLite API. | Read back the ordered transfer and audit rows written by C#. Their account IDs, units and logical identity must match the Lean rows. The live ledger projects the transfer into one debit and one credit. |
| Rust | The manifest binds the native Rust executable and the UTF-8 static content. The program creates a resource directory containing the identity and exact content bytes. | Read the files from disk. A matching identity and body produce one rollout row. The HTTP reader resolves the published tenant and subject to the exact body. |
| SQL | A parameterized SQLite script carries its own implementation digest. The driver binds signed values and executes the script transactionally against a private SQLite database. | Read every inserted row in insertion order. Two matching rows publish one transfer and one audit. Queries against the live ledger and audit rows independently measure the postings and the audit. |
| Infrastructure | A versioned declarative `StaticRoute` resource names its tenant, resource name and content. The local provider reconciles that resource into a private candidate directory. | The declared target must equal the signed grant target. Reading the realized files recovers a rollout observation. Publishing it makes the resource available at `/sites/<tenant>/<subject>` in the running server. |

## What Lean checks

`AssuranceRuntime.Adapter.observe` defines the row sequence for one normalized artifact. Each row includes tenant, subject, attempt, actual artifact digest, effect tag and its payload. `conforms` tests exact list equality. Matching a tag alone cannot establish correspondence. Dropped or duplicated rows, reordering, bad account or amount, a different route, and changed content each change the observation.

`correspondence` proves that checked rows have the specified identities and payloads, that their tags equal the ordered authorized plan, and that every tag is authorized in the supplied context. `transfer_balances` proves that the signed sum of the projected postings is zero. Both are kernel-checked theorems. The binding between native application behavior and those theorems is explicit in the adapter. [Lean definitions and proofs](AssuranceRuntime/Adapter.lean) and [proof controls](Tests/Adapters.lean)

1. The public service authenticates the request, grants and CI evidence through v0.13. It reads the manifest bytes once, checks their SHA-256 and requires the named implementation to match the installed profile.
2. The selected writer runs against a private candidate. The bridge reads the **result** of that execution and sends it to the compiled Lean observation checker. Staging files and subprocess activity are internal operations outside the modeled domain effects.
3. Under the tenant authority store's SQLite write lock, the service runs the original Lean gate before each public effect. It checks the clock again after the gate returns. A constrained insertion publishes the checked row and records the authorization receipt. Trigger-generated writes from that insertion are denied.
4. The service reads the live rows back in insertion order and invokes the checker again before commit. Application data, receipts and final attempt state share one SQLite transaction. Redelivery returns the persisted receipt. An exception rolls back the batch. A rollout is visible to concurrent HTTP readers only after commit.

The installed application profile pins the native gate, observation checker, language artifacts, bridge and HTTP reader. The four permitted implementations are trusted local programs with access to their process environment. The proofs and controls cover the specified adapters and observations. They assume an exclusive writer, protected installed code and database schema, authentic evidence, SQLite isolation and durability, a trusted clock, and faithful decoding of the signed manifest and SQLite/file data. This work does not certify arbitrary C#, Rust, SQL or infrastructure programs. The ledger records local postings without a solvency rule or external payment rail. The infrastructure provider serves immutable local routes with an existing listener. Cloud control planes and general-purpose orchestrators require their own correspondence models.

## Reproduce

The tested target is x64 Windows. Put the pinned Lean 4.35.0 toolchain and Rust compiler on PATH. Use Python 3.11 or newer with SQLite supporting STRICT tables, the Python packages in `runtime/requirements.txt`, the Windows x64 .NET Framework C# compiler, and Windows SQLite. Allow loopback HTTP between the validator and its local server. The tests use fresh disposable stores and role keys.

From this project directory, run:

```powershell
python -m pip install -r runtime/requirements.txt
python -B validate_v014.py ../my-v014-validation
```

The output path must be fresh. The validator builds both native executables and the Lean gate/checker, replays the kernel, runs signed positive and negative cases, and reruns the earlier milestone suites. Four additional controls authorize deliberately incorrect implementations with fresh keys in a separate store. The controls compile altered C# and Rust and run altered SQL and infrastructure assets. Each has enough authority to reach the observation checker. Evidence retains public signed inputs, the observed rows and HTTP bodies, rejection reasons and SQLite stores. New builds may produce different executable digests. The validation fixtures sign the digests from that build.

Use `runtime/app_service.py DATABASE ROOTS init|publish|prepare|execute` with the same arguments as the v0.13 CLI. Use the policy `assurance-applications/1` and a dedicated store. The accepted manifests under the results directory illustrate the four artifact schemas. To serve the published routes, run `python -B adapters/serve.py DATABASE 0`. Its first output line is the allocated loopback port. [Application service](runtime/app_service.py), [bridge](runtime/applications.py), [HTTP reader](adapters/serve.py) and [validation](runtime/validate_adapters.py)
