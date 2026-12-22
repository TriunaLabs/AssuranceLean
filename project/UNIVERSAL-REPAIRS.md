# Minimum repairs with a universal correctness proof

The [repair selector](REPAIR-SELECTION.md) ranks these minimum edit sets and checks the selected programs in Lean.

The [review contract](REQUIREMENT-CORRECTNESS.md) exposed 94 defective SQL implementations and 30 defective event policies in each domain. The synthesizer now produces all least-cost repairs within the edit menu below. A winner must meet the contract for **every finite serialized history** in the Lean model.

## A three-edit repair

SQL trial 67 allows stale tickets, overwrites receipts and delays reopening until notification. The same defects occur in both examples.

- Research joins a cohort manifest and an independent count by run. Losing the count must immediately reopen the review.
- Prior commercial use joins an operation and an observed build effect by transaction. Losing that observation must also immediately reopen the review.

One minimum repair adds `c.current=k.revision` to the join, changes the receipt conflict action to `DO NOTHING` and restores the phase assignment in the publication update. Two edits cannot satisfy all three obligations. There are eight minimum choices. Either the join or a filter can enforce freshness. Four different edits can prevent a second write. All eight choices restore the publication assignment.

Event policy 28 needs three changes too. Replace the revision-zero restriction with a stale-ticket veto, reopen during publication and veto either an existing receipt or an already approved phase. Both options are minimum.

## Results

| Profile | Family | Unchanged | One edit | Two edits | Three edits | Minimum repair scripts |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Research | SQL | 19 | 54 | 37 | 3 | 185 |
| Research | Event policy | 4 | 15 | 13 | 2 | 36 |
| Prior commercial use | SQL | 19 | 54 | 37 | 3 | 185 |
| Prior commercial use | Event policy | 4 | 15 | 13 | 2 | 36 |

Each cost column counts source implementations. The last column counts tied edit sets separately and excludes unchanged sources. Different scripts may produce the same target. Per domain, 49 SQL sources and six event policies have multiple minimum repairs.

The separate revision-ceiling control has exactly one minimum repair. Remove `c.current<=2`. The search replays the five-call counterexample from the [equivalence study](UNIVERSAL-TRANSFER.md). Lean checks the uncapped implementation for arbitrary revisions.

## What minimum means

Each offered edit costs one. A script is a subset of the original program's available edits in a fixed order. Removal and replacement of the same restriction are mutually exclusive. Replacement is offered when the corresponding freshness check is missing. The search includes the empty script.

| Family | Available local edits |
| --- | --- |
| SQL freshness | Check revision equality in the join or in a filter. Remove the revision-zero filter or replace it with equality. Remove the extra ceiling on the control. |
| SQL single receipt | Preserve the first receipt on conflict, require no prior receipt, require pending phase or exclude approved phase. |
| Event guard | Add a veto for a moved revision, spent receipt or approved phase. Remove the later-revision veto or replace it with a moved-revision veto. |
| Publication | Restore the phase assignment in the SQL update or turn on immediate reopening in the event policy. |

The proof excludes every cheaper script in this grammar. It makes no claim about arbitrary rewrites, engineering effort, runtime cost or which tied repair is preferable.

## How it works

1. [The search](runtime/test_universal_repairs.py) derives an edit menu from each implementation and replays the earlier failure histories against fresh synthetic stores. It tries increasing costs through the first passing cost, including ties. Identical targets share executions within a profile. Passing the probes proposes a candidate.
2. [The Lean checker](Tests/UniversalRepair.lean) takes its sources directly from the checked catalogs. It reconstructs the edit space and renders the winning SQL statements and event policies. Each rendered target must equal the proposed output. SQL uses the inductive review proof. For event policies Lean also proves equivalence to a verified relational model on every history.
3. [The minimum theorem](AssuranceLean/UniversalRepair.lean) requires a proof for every winner and a concrete contract divergence for every cheaper script and omitted tie. An inconclusive check stops validation. The generated replay checks coverage, including the zero-edit cases, and audits theorem dependencies.

These proofs inherit the review model's assumptions about atomic serialization, evidence interpretation and valid credentials. The runtime executes synthetic examples. SQLite internals, crashes, real-world evidence authenticity and legal or scientific conclusions remain outside the theorem.

## Reproduce

From the project directory with the pinned toolchain and runtime dependencies, choose an unused output directory.

```sh
python -B validate_stategraph.py ../validation/repair-run
```

Open `universal-repairs/report.md` for the per-source edit sets. In `research.json` and `prior-use.json`, each target ID indexes `programs` for exact SQL, veto lists and runtime observations. `UniversalRepairReplay.lean` contains the batch theorems and `validation.json` contains hashes. The GitHub evidence artifact stores these files under `stategraph/universal-repairs/`.
