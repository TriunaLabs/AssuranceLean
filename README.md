# AssuranceLean

[Engineering assessment and verification priorities](BASELINE.md) · [Requirement gap ledger](GAPS.md)

[Review a signed handoff and reopened decisions](CONTROLS.md) · [AL-15 gap audit](GAP-AUDIT.md)

**Research preview · v0.16.0-alpha.1 · Lean 4.35.0.** Reproduce the native proof checks, refund race, signed export observer and calibration history from a tagged checkout. [Release and validation exercise](REPRODUCE.md)

**Would you approve a payment change if the ledger balanced and CI passed?** A debit of 18 and a credit of 18 balance perfectly. If the customer requested 17, the system still charged the wrong amount. This repo shows how to state the stronger rule in Lean, check its proof, and compare the rows an adapter actually wrote with the authorized request before committing them.

**[Start the HTML walkthrough: review a payment change with Lean](https://triunalabs.github.io/AssuranceLean/)**. Follow the design decision, predict the checker’s result, then change one line and make a proof fail. Continue with deployment revocation, tenant isolation and retry recovery. Reading requires only a browser. The [companion Lean file](docs/Walkthrough.lean) runs against the project with Lean 4.35.0. For offline reading, open `docs/index.html` in a checkout.

**[Browse the user stories](https://triunalabs.github.io/AssuranceLean/stories.html)** to find a decision that matters to a customer, operator, architect, auditor or agent developer. Each story includes an acceptance exercise and its current evidence level. The **[proof explorer](https://triunalabs.github.io/AssuranceLean/proofs.html)** lets you follow the report dispatch theorem into its citation, spending and handoff rules, expand the actual Lean statements, and regenerate the map locally.

| Try another design review | What you can check |
| --- | --- |
| [Follow a CodeGuard review](project/CODEGUARD.md) | See Lean identify two unsupported debits, confirm the corrections and block stale review evidence. |
| [Check enterprise invariants, deployment drift and Rust](project/ENTERPRISE.md) | Compare compiled Rust with Lean and see why restoring a private network boundary leaves an old reservation fenced. |
| [Trace a guarded execution](project/GUARDED-EXECUTION.md) | Follow a research review and a prior commercial use packet through reservation, a lost reply and a late objection. |
| [Follow a decision through delayed revalidation](project/SELECTIVE.md) | See how a missed deadline, a new objection and a changed proof affect research and prior commercial use. |
| [Find the smallest unsupported approval](project/COUNTERMODELS.md) | Compare Lean, an independent countermodel search and the compiled review gate across research and prior commercial use. |
| [Compare evidence for research and prior commercial use](project/ARGUMENTS.md) | Follow two independent arguments through expiry, a claim-wide challenge and recovery. See why a cycle cannot support itself. |
| [Transfer verified review findings](project/KNOWLEDGE.md) | Replay a research counterexample in prior commercial use and see which applications reopen when the evidence changes. |
| [Transfer findings across different implementations](project/SEMANTIC-TRANSFER.md) | See how a relational SQL failure predicts the same rejected commit in an append-only event log. |
| [Prove equivalence over arbitrary histories](project/UNIVERSAL-TRANSFER.md) | Compare 226 transfers and reproduce a five-call counterexample that passed the original probes. |
| [Check universal requirement correctness](project/REQUIREMENT-CORRECTNESS.md) | See which implementations satisfy the review contract and which share a defect. |
| [Synthesize minimum universal repairs](project/UNIVERSAL-REPAIRS.md) | Compare all least-cost SQL and event policy repairs with proofs over arbitrary finite histories. |
| [Select among minimum repairs](project/REPAIR-SELECTION.md) | See why the selector prefers one universally correct repair and where a future requirement could change the decision. |
| [Revalidate after a requirement change](project/REQUIREMENT-EVOLUTION.md) | Find which verified programs overwrite an earlier receipt when reconsideration becomes possible, then check their minimum repairs. |
| [Discover breaking requirement changes](project/REQUIREMENT-DISCOVERY.md) | Explore which new inspection permissions let a reopened review approve, and check minimum repairs for any combination. |
| [Generate changes from existing checks](project/REQUIREMENT-GENERATION.md) | Find which approval rules depend on a single SQL condition or event veto, then prove the smallest set of backup checks. |
| [Find combinations of missing checks](project/CHECK-COMBINATIONS.md) | See which pairs defeat the verified backups and how many checks must be restored for every combination. |
| [Derive repairs from failing SQL](project/STRUCTURAL-REPAIRS.md) | Follow a failed review from the observed counterexample to a new SQL guard. See why a plausible repair blocks Alice's valid approval. |
| [Synthesize minimum transaction repairs](project/TRANSACTION-REPAIRS.md) | Find every least-cost fix for the 13 faulty SQL designs and have Lean check the repairs against fresh executions. |
| [Generate alternative SQLite implementations](project/TRANSACTION-ALTERNATIVES.md) | See which two concurrent schedules expose all 13 faulty designs across research and prior commercial use. |
| [Check real SQLite review transactions](project/TRANSACTIONAL-REVIEW.md) | Race two reviewers against evidence changes and have Lean check the observed commit order and receipts. |
| [Find unsafe concurrent reviews](project/CONCURRENT.md) | Interleave two reviewers and an evidence writer. Discover when atomic reopening, revision comparison and single ticket consumption are necessary. |
| [Find stale approvals](project/STATEGRAPH.md) | Search for valid sequences that leave research and prior commercial use claims unsupported. Have Lean prove the repaired workflow safe for every finite history in the model. |
| [Compose two report contracts](https://triunalabs.github.io/AssuranceLean/#composition) | Trace an omitted premise or excessive grant to the package that refuses the handoff. [Combined proof and replay](examples/contract-composition/README.md) |
| [Review external premises](https://triunalabs.github.io/AssuranceLean/#premises) | Remove the refund writer’s signed evidence or expire the export observer’s evidence. See exactly which guarantee needs review. [Reproduction steps](project/EXTERNAL-PREMISES.md) |
| [Trace a calibration correction](https://triunalabs.github.io/AssuranceLean/#case-history) | Find which machine releases and batch acceptances used a corrected certificate. Compare the evidence available at acceptance with what a reviewer knows today. [Reproduce the queries](project/CASE-HISTORY.md) |
| [Verify a signed export](project/SIGNED-EXPORTS.md) | Compare the producer’s scoped, signed digest with bytes retrieved through the consumer path. Replay missing, altered and wrong-job evidence with a compiled Lean gate. |
| [Write an assurance declaration](https://triunalabs.github.io/AssuranceLean/#language) | Declare a workflow invariant, a three-way evidence decision or a typed effect contract. Inspect open and checked obligations with `#assurance_explain`. [Language guide and critical gaps](project/LANGUAGE.md) |
| [Race two partial refunds](https://triunalabs.github.io/AssuranceLean/#refunds) | Two requests for 35 and 25 compete for the last 40 units of one capture. Replay both orders and inspect the committed rows, the [cap proof](https://triunalabs.github.io/AssuranceLean/proofs.html#refunds) and the [reproduction script](examples/partial-refunds/validate.py). |
| [End-to-end report review](https://triunalabs.github.io/AssuranceLean/#report-workflow) | Submit one author proposal, run all three gates, and inspect the reservation and reviewer inbox after each outcome. [Runnable workflow](examples/report-review/README.md) |
| [Reviewer access after dispatch](https://triunalabs.github.io/AssuranceLean/#reviewer-open) | Open a delivered report while its read grant is active, then observe what expiry or revocation changes at the next open. [Recorded access controls](evidence/reviewer-open.json) |
| [LLM tool permissions](https://triunalabs.github.io/AssuranceLean/#llm) | Prove that a draft can be created for the current tenant and a send requires approval of the exact recipient and body. Try changing the text after approval. [Runnable contract](docs/LLMToolContract.lean) |
| [Citations](https://triunalabs.github.io/AssuranceLean/#citations) · [Spending limits](https://triunalabs.github.io/AssuranceLean/#spending) · [Agent handoffs](https://triunalabs.github.io/AssuranceLean/#handoffs) | Check exact passage provenance, cap reservations across retries, and constrain delegated rights and expiry. [25 control verdicts](evidence/llm-contract-controls.txt) |
| [Support dashboard privacy](https://triunalabs.github.io/AssuranceLean/#privacy) | Prove that changing a private ticket note preserves the public view. Refute that claim when a debug column exposes the note length. |
| [Release decision cache](https://triunalabs.github.io/AssuranceLean/#cache) | Prove a label change leaves a cached approval valid when its inputs agree. Check the decision just before and at expiry. |
| [Render artifact observer](https://triunalabs.github.io/AssuranceLean/#render) | Run the read-only observer against local files and distinguish a confirmed match, a contradiction and insufficient evidence. [Replay all eight controls](project/ARTIFACT-OBSERVATION.md) |

### What an architecture review should establish

| Review question | Evidence in this project |
| --- | --- |
| Does the interpreter implement the stated payment policy for every modeled input? | Lean checks a theorem connecting successful execution to the independent acceptance predicate for arbitrary requests, programs, capabilities and receipts. [Typed interpreter and proof](project/AssuranceLean/PaymentWorkflow.lean) |
| Can an authorized implementation still do the wrong thing? | The SQL negative control has valid authority. Its staged charge is wrong, the checker rejects it, and the published store has zero events for that attempt. [Reproduction and independent query](sql-property-pilot/README.md) |
| What connects the theorem to the deployed effect? | The bridge decodes actual writes, the runtime checks authority at the effect boundary, and the local store commits atomically. Applying the theorem depends on faithful observation, protected state and exclusive mediation. [Correspondence and assumptions](project/ADAPTERS.md) |

**Status: validated proof of concept.** The four adapters exercise two local applications. An external payment rail or cloud provider would need its own effect mapping, independent observations and recovery controls. The next adoption milestone is an outside engineer reproducing the result. [Maturity roadmap](ROADMAP.md)

### Where the pieces fit

| Component | What you can try |
| --- | --- |
| AssuranceLean | Express prerequisites, guarantees and permitted effects. Build Lean proofs for payment and deployment workflows. [Project guide](project/README.md) |
| AssuranceLib | Discover a rule, use it against a pinned goal, repair a failed proof and publish a kernel-checked contribution for a second agent. [Agent walkthrough](project/AGENT-PROOFS.md) |
| AssuranceRuntime | Run signed requests against C#, Rust, SQL and local infrastructure adapters. Inspect the receipts and the effects observed at commit. [Adapter guide](project/ADAPTERS.md) |

## Inspect a payment receipt

Open the [payment receipt explorer file](examples/payment-receipts/index.html) on GitHub, choose **Download raw file**, then open the saved HTML in a browser. It works offline with the recorded fixtures. In a checkout, open `examples/payment-receipts/index.html` directly.

| Observation | Candidate SQL | Altered charge |
| --- | --- | --- |
| Signed request and preparation decision | 17 units, allowed | 17 units, allowed |
| Staged charge and audit | 17 and 17 | 18 and 17 |
| Published events | Charge and audit | Zero rows |

Choose **Evidence freshness** to see what happened after an equivalent SQL edit. To inspect your own replay, run the SQL pilot below and choose **Open local result.json**. Select `validation/sql/new-sql-run/result.json` for a paired run or `validation/sql/faulty-sql-run/result.json` for a failed candidate. Your file stays in the browser.

The [maturity roadmap](ROADMAP.md) describes independent reproduction, support for new domains, a staging pilot for render-job completion, and the remaining product integration work.

## Try proof reuse

Install Lean and Lake 4.35.0 and Python 3.11 or newer. From a PowerShell prompt at the repository root, list the available propositions or run the paired benchmark. Choose a fresh output directory for each validation.

```powershell
Set-Location project
python -B agent/workflow.py --store ../goals.sqlite goals
python -B agent/validate.py ../validation/agent
```

On nine obligations, two shared theorems reduced downstream proof attempts from **25 to 9**. Constructing, publishing and reloading those theorems brought the total to **20 attempts**. These are counts of proof recipes tried by Lean on this workload. The recorded setup time exceeded the downstream time saved in this run. [Measurements](evidence/proof-reuse.json) · [Control verdicts](evidence/agent-controls.json) · [Exported Lean proofs](examples/AssuranceAgentContributions.lean)

## Try the SQL property ledger

The pilot tracks one property on Windows x64. A signed fixture requests a transfer of 17 units. The genuine SQL commits charge and audit rows of 17, plus postings of −17 and +17. The negative control stages a charge of 18 and an audit of 17. The checker rejects it, leaving zero published events or postings for that attempt.

Install the pinned Lean toolchain and put its executables and Rust on PATH. The adapter fixtures also require the Windows x64 .NET Framework C# compiler, Windows SQLite, and Python with SQLite STRICT table support. Start at the repository root.

```powershell
python -m venv .venv
& .\.venv\Scripts\python.exe -m pip install -r project/runtime/requirements.txt
& .\.venv\Scripts\python.exe -B sql-property-pilot/validate.py validation/sql
Get-Content validation/sql/summary.json
```

The pilot builds local executables, replays the Lean kernel check, and creates fresh signed test fixtures. Its report shows a baseline, a stale observation after an equivalent SQL edit, a successful replay, an attempt to reuse evidence across different SQL bytes, and a failed replay for incorrect SQL. [Commands and evidence files](sql-property-pilot/README.md)

## Run all four adapters

Allow local loopback HTTP for the route checks. From the repository root after the Python setup above, run the adapter validator with a fresh output path.

```powershell
Set-Location project
& ..\.venv\Scripts\python.exe -B validate_v014.py ../validation/adapters
```

The validator retains proof logs, adapter receipts, observations and SQLite stores. Its filename identifies the milestone that introduced the four adapters. The v0.15 agent checks run separately using the first example above.

## Scope

The Lean correspondence theorem connects checked observations to a modeled intent. Applying it to an actual effect relies on faithful observation, protected installed code and storage, SQLite transaction semantics, valid signing authority and a trusted clock. The demonstrations use local ledger postings and a local HTTP route provider. The read-only render observer has a separate model and assumes a trusted manifest and an independently obtained consumer file. [Adapter theorem](project/AssuranceRuntime/Adapter.lean) · [Recorded render controls](evidence/render-observer.json) · [MIT license](LICENSE)
