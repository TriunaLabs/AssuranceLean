# AL-06 · CodeGuard, test integrity and review evidence

A signed report has no findings. Is it enough to stage a review packet? Only when every required tool actually completed in scope, the implementation and required test are bound, the independent review is current, the billing challenge passed and the separate runtime grant still applies.

## Two deliberate defects

The synthetic billing service has five Boolean inputs. An authorized first debit needs the same tenant, a current policy and an observed destination. The operation key must be unused.

| Synthetic review | Changed implementation | Counterexample returned by Lean |
| --- | --- | --- |
| Research · `conditional-statement-review@1` | Omits authorization | Same tenant, current policy, observed destination, unused key and **no authorization** |
| Prior commercial use · `counsel-packet-review@1` | Omits destination observation | Authorized, same tenant, current policy, unused key and **unobserved destination** |

Both changes are held. The host compares Lean against a separate Python interpretation of all 32 inputs for each recognized implementation. The corrected implementation passes both challenges. An advisory change then makes the old reservation stale. A new run, independent review and fresh grant stage one redacted local packet in each profile. A duplicate request produces no second packet. No money moves.

## Run the checks

Use this revision of main, the [preview prerequisites](../REPRODUCE.md), Git and Node.js 20 or later. From the repository root use fresh directories.

```sh
python -B project/validate_countermodels.py validation/countermodels
python -B project/validate_codeguard.py validation/codeguard --source validation/countermodels
```

- `validation.json` records the kernel checks, 512 gate comparisons, witnesses, stale decisions and effect counts.
- `results.json` records the synthetic Git revisions, file fingerprints, analyzer versions, findings, checks and correction links. Temporary Git IDs and test keys can differ between runs.
- `research-view.json` and `prior-use-view.json` contain advisory projections of the original failures. They carry no grant.

The [Lean model](AssuranceRuntime/CodeGuard.lean) proves mandatory evidence membership, candidate and expiry checks, blocking of critical findings and counterexamples, the guarded debit conditions and duplicate prevention. Every returned witness belongs to the searched list and satisfies the modeled defect on that same input. The corrected transition has no violating input in any list. [The controls](Tests/CodeGuardControls.lean) audit proof dependencies and exercise both positive and negative decisions.

The preview compares each run with the [published results](../evidence/codeguard.json). A source correction affects quality, billing, review and staging. An advisory revision affects supply-chain evidence, review and staging. The adapter compares its ordered dependency walk with an independent reverse search. It reruns the bounded fixture in full before accepting a fresh decision.

## Trust and scope

The [runtime](runtime/codeguard.py) consumes a signed event and compares it with a separate trusted source and the mirror's current candidate ref. It checks the exact ordered merge parents. Git reads the base, head and merge trees without checking out the candidate. The reader bounds file counts, path forms, modes and byte sizes. It records file, diff and symbol evidence and reports exact-content rename candidates. The reviewed fixture permits changes to its service, named test and documentation. Other executable changes block eligibility.

The [parser worker](runtime/quality_worker.py) runs with an isolated Python interpreter and a temporary working directory. It never imports candidate modules or executes candidate tests. It recognizes three specific pure expressions in `service.py`. Unsupported expressions, unavailable tools and failed parses cannot count as successful analysis. The Node worker reads JavaScript on standard input in syntax-check mode. These process and input limits do not provide a hostile-code operating system sandbox.

| Evidence | Qualification and limits |
| --- | --- |
| Python syntax and test integrity | Local AST observations of removals, changed assertions, constant tests, skips, early exits, mock substitutions, empty bodies and protected paths. These are candidates for review. |
| Node syntax | Actual syntax checks only. No package installation or candidate scripting. |
| Billing replay | Lean and an independent finite interpreter. The mapping from syntax to that model is trusted adapter code. |
| Roslyn, NuGet, npm, Semgrep, Snyk and Slop | Registry entries and external observation intake only. Required unavailable analyzers hold the decision. SARIF input alone is partial, including a report with zero findings. |

A protected host owns the mirror, event source, current policy, analyzer selection, controls, role roots, clock, signer and runner. The [baseline](codeguard-baseline.json) pins the local replay inputs. Candidate-authored changes to this baseline cannot be treated as independently approved. In a deployment, keep the trusted copy outside the candidate tree. The public preview runs synthetic regression tests with generated keys. It issues no production GitHub merge approval.

## Decision and invalidation

1. A CI signature binds the scope, actual revisions, run ID, rules, configuration, advisory and dependency fingerprints. The operator records a fence before analysis. A stopped or exhausted queue cannot start a new scan. Attempts and accepted evidence bytes have ceilings derived from the AL-04 policy, separate from the staging debit. Parser timeouts are bounded. There is no automatic retry loop.
2. The gate checks completeness, identity and exact evidence binding. A different role signs the review. A false-positive disposition needs a reason, expiry and exact finding and snapshot. High or critical observations and confirmed counterexamples remain blocking.
3. The service signs a check for the exact merge and evidence. A passing check is one prerequisite to [AL-04 staging](GUARDED-EXECUTION.md). Signed receipts, reports and the editor cannot authorize staging by themselves.
4. Dispatch samples the current event and mirror again. An explicit invalidation records the affected claims and advances the durable revision, so restoring old values cannot revive the previous reservation. The host must deliver changes to the adapter. The check is a local fence with no atomic control over a separate Git hosting provider.

## Advisory tools

Open [the VS Code extension folder](codeguard-vscode) in an extension development host. Use **CodeGuard: Load Advisory Report** and select a local view JSON file. The Explorer tree retains the historical result, obligation, analyzer status and route. A matching file and source anchor permit inline warnings. Editing withdraws them, including after undo. A new report is required. The replay checks the JavaScript view model against both actual exports. The graphical extension host is outside the automated test.

The view JSON includes dependency edges, affected consumers and the modeled requester-to-audit route for a RepoCanvas adapter. The original CodeGuard v0.2 extension and standalone Slop v2.0 sources were unavailable. These are new repository-native components. Compatibility with those prototypes, a live RepoCanvas connection, external scanner qualification and continuous production monitoring remain open.
