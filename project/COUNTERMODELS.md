# AL-02 · Check the proof, challenge the policy and compare the implementation

Can the review gate approve a backup observation without reconciliation? The research case uses a cohort measurement and a second cohort record. The prior commercial use case uses an execution observation and a separate transaction record. In each case the backup needs independent confirmation. A current review is mandatory. A live adverse finding vetoes both routes.

[Review law](AssuranceLean/ReviewLaw.lean) · [Finite checker](AssuranceLean/Countermodel.lean) · [Native controls](Tests/ReviewProofs.lean) · [Runtime exercise](runtime/review_correspondence.py)

## Findings in each profile

The same six observations vary independently. They are context, direct evidence, backup, confirmation, recorded review and adverse evidence. Context combines correspondence, coverage and the required parent. The protected rule requires context, review, no veto and either direct evidence or a confirmed backup.

| Policy | Ready out of 64 | Unsupported | Smallest counterexample, listing all true inputs |
| --- | ---: | ---: | --- |
| Original | 5 | 0 | Entailed over this domain |
| Omit reconciliation | 6 | 1 | Context, backup, review |
| Ignore the veto | 10 | 5 | Context, direct evidence, review, adverse evidence |
| Substitute an always-present observation for review | 10 | 5 | Context, direct evidence |

The three changes are deliberate test mutations. The search receives each candidate rule and finds the inputs itself. Cost counts true inputs, with equal weight for each. It says nothing about severity, likelihood, repair size or minimum real-world evidence. The original has accepting inputs. No decision dispatches an action.

## Evidence chain

1. **Freeze the question.** The [validator](validate_countermodels.py) pins the review law source and the two scoped fixture mappings. It records source digests before the check, requires the pinned Lean toolchain and checks the imports and tactics. Changed pins require an explicit reviewed diff. A locally editable digest cannot establish who approved a change.
2. **Search independently.** The [Python search](runtime/countermodels.py) uses combinations of observations and set inclusion. It checks the implementation premise and negated conclusion on the same assignment. An incomplete scan with no violation returns `bounded-no-witness`. The exhaustive path separately checks for satisfying premises.
3. **Check the logic.** Lean builds its own truth assignments recursively. `represented` covers every Boolean interpretation of a declared finite domain. `exhaustive_iff` proves soundness and completeness of countermodel membership. `entails_iff` characterizes an empty exhaustive result. `minimum_iff` rules out any cheaper countermodel. The generated witness theorems use kernel reduction. A separate axiom audit accepts only the existing project allowlist.
4. **Connect to the implementation.** `corresponds` proves the translation to AL-01's `reviewReady` for arbitrary snapshots and supplied parent results of this three-route claim shape. The bypass variant assumes positive substitute evidence. The host exercises [ArgumentPolicy](runtime/arguments.py) and the compiled [gate](ArgumentGate.lean) using signed synthetic evidence and unobserved sources for false inputs. Test copies have distinct labels for batching. Each profile has 256 observed rows. The checker compares all decisions and active routes, then checks the unmodified signed ledger at the review expiry and on both sides of a late adverse record.
5. **Retain scope and dependencies.** The compact export records type and proof-body references, structural fingerprints, theorem endpoints and transitive axiom sets. The host computes scoped reachability and reverse impact. It compares one small root against the full exporter. Changing the required rule reaches the safety theorem while leaving AL-01's grounding theorem outside that closure. Structural fingerprints support comparisons. SHA-256 pins source and compiled artifact bytes separately.

## Reproduce

Use the [preview prerequisites](../REPRODUCE.md) and a fresh directory. From the repository root run

```sh
python -B project/validate_countermodels.py validation/countermodels
```

| File | What to inspect |
| --- | --- |
| `inputs.json` | Source and configuration digests |
| `search.json` | Independent violations, counts, witnesses and cost |
| `native.json` | Native premise and target truth tables |
| `observations.json` | Profile mappings, batch commitments, observed results and clock checks |
| `Certificates.lean` | Six minimum-witness proofs and eight proofs that all observed decision bits match the model in enumeration order |
| `references.json` | Direct edges, scoped closure, axioms and change impact |
| `receipt.json` | Successful run, artifact digests, checker identities and rejected controls |

The normal preview replay retains this directory in its evidence artifact. Treat partial output without a successful receipt as inconclusive. Rerun against current inputs after any source, toolchain, target, mapping, gate or evidence change. Store each run separately.

## Scope

The Python and Lean algorithms are separate implementations in the same project. Kernel replay adds a check of the compiled proof and shares Lean's trust assumptions. The host supplies signed observations, labels, mapping and executable identity. The universal bridge starts at the native review predicate. The binary and adapter comparison covers the listed finite cases. No theorem here authenticates deployment, establishes scientific truth or supplies a legal conclusion.

Open work includes general proof-strategy scheduling, protected cross-repository requirement approval, checker diversity beyond these finite controls, broader transition correspondence and automatic repair scheduling for changed proof dependencies. Dependency references establish use in elaborated declarations. They do not establish logical indispensability.
