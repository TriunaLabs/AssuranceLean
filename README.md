# AssuranceLean

AssuranceLean is a research preview for proving what a workflow may do and checking whether that proof applies when the workflow runs. A payment illustrates the distinction. Lean specifies a charge and a matching audit. The runtime authenticates the request, reads the rows the SQL adapter actually staged, and checks both amounts before committing the transaction.

| Component | What you can try |
| --- | --- |
| AssuranceLean | Express prerequisites, guarantees and permitted effects. Build Lean proofs for payment and deployment workflows. [Project guide](project/README.md) |
| AssuranceLib | Discover a rule, use it against a pinned goal, repair a failed proof and publish a kernel-checked contribution for a second agent. [Agent walkthrough](project/AGENT-PROOFS.md) |
| AssuranceRuntime | Run signed requests against C#, Rust, SQL and local infrastructure adapters. Inspect the receipts and the effects observed at commit. [Adapter guide](project/ADAPTERS.md) |

## Inspect a payment receipt

Download the [standalone payment receipt explorer](https://github.com/TriunaLabs/AssuranceLean/raw/refs/heads/main/examples/payment-receipts/index.html) and open it in a browser. It works offline with the recorded fixtures. In a checkout, open `examples/payment-receipts/index.html` directly.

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

The Lean correspondence theorem connects checked observations to a modeled intent. Applying it to an actual effect relies on faithful observation, protected installed code and storage, SQLite transaction semantics, valid signing authority and a trusted clock. The demonstrations use local ledger postings and a local HTTP route provider. The public release covers the v0.15 agent workflow and the SQL property ledger pilot. [Theorem](project/AssuranceRuntime/Adapter.lean) · [MIT license](LICENSE)
