# Reproduce v0.16.0-alpha.1

This research preview gives an outside engineer a fixed revision to evaluate. The release covers the native suite, three kernel checks and the refund, signed-export and calibration replays. The README links separate reproduction procedures for the four adapters, LLM contracts and agent proof-reuse benchmark.

## Run from a clean checkout

Install Git, Python 3.11 or later and the Lean 4.35.0 toolchain with Lake. Linux also requires bubblewrap and permission to create the namespaces it uses. On Windows the native increment regression uses Lean type ascription when Lake reports that the sandbox requires Linux. The native log records the path taken.

```sh
git clone --branch v0.16.0-alpha.1 --depth 1 https://github.com/TriunaLabs/AssuranceLean.git
cd AssuranceLean
python -m venv .venv
```

Activate the environment with `source .venv/bin/activate` on Linux or `.\.venv\Scripts\Activate.ps1` in PowerShell. The driver runs Lake inside `project/`, where `lean-toolchain` selects the compiler.

```sh
python -m pip install -r project/runtime/requirements.txt
python -B project/validate_preview.py validation/first-replay
```

Read `validation/first-replay/summary.json`. Each step has a log in that directory. Use a fresh output directory for each run. Linux CI runs the same driver. The signed examples generate fresh test keys and synthetic inputs. Compare verdicts and affected decisions across runs. Their signatures and digests depend on the generated keys.

## Independent review exercise

| Question | Evidence to inspect | Expected result |
| --- | --- | --- |
| Can two refund requests spend the same remaining balance? | `refunds.log`, the [refund proofs](project/AssuranceRuntime/Refunds.lean) and [transaction code](examples/partial-refunds/validate.py) | With 40 units left, competing requests for 35 and 25 cannot both book. The second writer rereads the committed balance. Four schedules and eight boundary requests pass. |
| What if the download succeeds but its signed producer manifest is missing? | `exports.log` and the [signed export controls](project/runtime/test_signed_export.py) | Matching signed bytes can establish a match. Substituted bytes yield a mismatch. An absent manifest yields an indeterminate verdict. |
| Which historical decisions relied on the corrected calibration revision? | `history/summary.json` and `history/historical-explanation.json` | The interval correction flags two decisions and the withdrawal flags four. Replaying the first decision at its acceptance sequence still explains the original acceptance. |

### Trace one requirement to a real write

**REQ-PAY-014.** For each capture, total committed refunds in integer minor units must never exceed the captured amount.

1. Read `refund_history_within` for the invariant over a serialized history. Read `refund_book_iff` to see when an eligible request must book. A system that always refuses could satisfy the cap alone.
2. Follow `posting` in the [adapter](examples/partial-refunds/validate.py). Locate the acquisition of the SQLite writer, the read of the existing refunds and the insert using the compiled gate's decision. Compare the stored rows in both competing orders with the [recorded tutorial controls](docs/refund-controls.js).
3. Identify one assumption that matters to your own system. For instance, another writer with direct permission to insert refunds could create entries outside this path. The race exercise covers the participating writers. Evidence of enforcement on every production write path is a separate deployment obligation.

For an independent reproduction, record the tag, commit, OS, toolchain, observed positive and negative verdicts, any setup corrections, and the assumption you identified. A third party can do this in their own checkout without access to the maintainers' environment. Independent extension, production adapter coverage and real-service recovery are open milestones. [Maturity roadmap](ROADMAP.md)
