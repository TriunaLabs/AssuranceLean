# v0.15 · Agent proof reuse

Agents can search the live AssuranceLib catalog, instantiate a rule for a project obligation, repair an unsuccessful proof, and publish a checked proof for another agent. The interface is local JSON over a CLI or a Python service object. It works offline with Python 3.11+ and the Lean/Lake 4.35.0 distribution on PATH.

## A first contribution

Run from the project root. Choose a SQLite file shared by the publishing and consuming agents.

```powershell
$store = "../agent-proofs.sqlite"
$goals = python -B agent/workflow.py --store $store goals | ConvertFrom-Json
$goal = $goals | Where-Object name -eq "AgentGoals.TwoWrites"
@{query="tenant writes"; domain="isolation"} | ConvertTo-Json | python -B agent/workflow.py --store $store discover --request -
$request = @{goal=$goal.name; pin=$goal.pin}
$answer = $request | ConvertTo-Json | python -B agent/workflow.py --store $store solve --request - | ConvertFrom-Json
if ($answer.verdict -ne "checked") { throw "proof failed" }
@{name="two_writes_isolate"; goal=$goal.name; pin=$goal.pin; recipe=$answer.recipe} | ConvertTo-Json -Depth 12 | python -B agent/workflow.py --store $store contribute --request -
```

A second process can now request `AgentGoals.TenantFlags` using its own goal pin and inspect `usedRules` in the returned receipt. For a standalone Lean import, call `export`, write its UTF-8 `source` field to the filename given by `module` with a `.lean` suffix, and build it in a project with the same dependencies. Importing the module registers the contributed theorems under `@[assurance_rule]`.

## Operations

| Operation | Input | Result |
| --- | --- | --- |
| `goals` | Empty object | Independently declared propositions, elaborated statements, operational premises and pins. |
| `discover` | Text query, optional domain | Registered rules ranked by lexical overlap with their name, type and notes. The records expose matched terms, domain, operational premises, proof dependencies and transitive axioms. |
| `solve` | Goal and its pin | Bounded search tries domain rules, the inherited proof tactic, rewriting and symmetric application. Each tried recipe and the used constants of the accepted proof are recorded. |
| `check` | Goal, pin and a recipe | Checks exactly the supplied recipe against the named proposition. |
| `repair` | Goal, pin and a failing recipe | Attempts the submitted recipe first and retains its diagnostic. Tries alternatives against the same proposition. A failed search returns a rejection. |
| `contribute` | Goal, pin, name and recipe | Independently re-elaborates the proposed contribution in the active library, audits its exact target, checks its axioms and replays the compiled module. Successful publication is atomic. |
| `batch` | Object with a `requests` list of goal-and-pin requests | Checks independent proofs in a single module and kernel replay. The batch must succeed as a whole. Each theorem has its own trial history and dependency receipt. |
| `export` | Empty object | Standalone Lean module source containing the checked, registered theorems for the active context. |

Commands accept `--request FILE` or `--request -` for UTF-8 JSON from stdin. Exit 0 indicates success, 1 a rejected proof or batch, and 2 a protocol, registry or toolchain error. Longer-running agents may import `Workflow` from `agent/workflow.py`, call `execute(action, data)` repeatedly and call `close()` when finished.

A recipe is a sequence of at most 12 structured operations. `apply` and `rewrite` take a list of registered rule names. `apply` uses local premises and bounded backwards search. `rewrite` simplifies with the named rules and discharges side conditions from assumptions. Other available operations are `symm`, `constructor`, `assumption`, `rfl` and the inherited `legacy` proof tactic. For example, `[{"op":"symm"},{"op":"apply","rules":["AssuranceLib.replay_stable"]}]` reuses the recovery theorem in the opposite direction.

## Adding obligations and checking a contribution

A project author adds a named definition or abbreviation of type `Prop` to `AssuranceAgent/Goals.lean` and records its domain, query and operational premises in `agent/goals.json`. Arguments and hypotheses are universally quantified **inside** the proposition. An agent receives the target's name and pin and supplies only proof operations. It can propose new proofs and compositions of registered rules. New vocabulary and trusted specifications enter through the project source.

The pin binds the goal identity and elaborated statement to the Lean version, package configuration, goal inventory and library source context. A change to that context creates a new catalog partition. Old contributions remain in their original partition. To migrate a proof, obtain the current obligation pin, recheck or repair its recipe, then publish the checked result in that context.

Lean verifies that the declaration is a theorem whose type is the exact independently named proposition. It collects constants from the proof body and audits the transitive axioms against `propext`, `Classical.choice` and `Quot.sound`. Successful modules also pass `leanchecker`. An unsolved goal, a weaker declaration type or an added axiom fails validation. The store serializes publications with `BEGIN IMMEDIATE`. A retry of the same contribution is idempotent. Reusing a name for a different submission fails. Each new service process rebuilds the active extension from stored recipes. No stored receipt substitutes for proof checking.

The trusted inputs are the installed toolchain, project specifications, existing library and domain metadata, the local workflow implementation and operator-controlled source files. A checked proof establishes its proposition under the recorded hypotheses. Applying it to a deployed system still depends on the operational premises. Search is bounded and can fail on a true proposition. Contributions receive mechanical validation. Domain-owner endorsement and product integration are separate activities.

## Reproduce the measurement

```powershell
python -B agent/validate.py ../my-v015-validation
python -B agent/validate_shared.py ../my-v015-publication-race
```

Use a fresh output directory. The validation driver acts as a publisher and a separate consumer with the same JSON operations available at the CLI. A final independent process uses the public CLI. The benchmark uses eight type-specialized obligations in two proof families and one unchanged authorization obligation. The baseline runs the released 16-rule library and its existing proof tactic. The reuse run adds two checked general theorems. Both runs use identical goal pins, search policy, batch size and kernel checks.

The primary unit is one attempted proof recipe, counted inside Lean before backtracking. The transcript includes rejected recipes. Publication and fresh-store materialization recheck proof bodies and are charged separately. The report includes downstream counts, setup-inclusive counts, dependency receipts, Lean invocation counts and observed wall-clock seconds. Candidate counts measure repeated search for this workload. Human time, model tokens and production agent productivity are unmeasured.

The second command starts two independent publishers against a fresh store, synchronizes their submissions and checks the database row count, revision and downstream usability. To replay the inherited library controls, run `lake env lean Tests/Construction.lean`, `lake env lean Tests/Library.lean`, `lake env lean Tests/Reuse.lean` and `lake env leanchecker AssuranceLib` after building the workflow.
