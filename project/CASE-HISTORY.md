# Trace a calibration correction across two workflows

A quality engineer learns that a calibration certificate was unreliable during part of its validity window. Which machine releases and batch acceptances need review? What evidence did their reviewers actually have?

The [tutorial](https://triunalabs.github.io/AssuranceLean/#case-history) uses two synthetic policies. A machine reading must be at most 4. A batch reading must fall between 8 and 12 inclusive. Each policy checks a signed request, approval, measurement and calibration certificate. The approval names the measurement by its signed-envelope SHA-256. The measurement names its calibration revision the same way. Two workflows can share a certificate while their approvals and measurements remain distinct.

![The north correction flags machine-10 and batch-19. Withdrawal also flags machine-09 and batch-20. Each decision shows its measurement tick and original acceptance sequence.](../docs/calibration-impact.svg)

Follow the arrows from each notice through the shared revision to the measurements and accepted decisions. The tick is when the measurement was taken. The sequence is when an acceptance or notice entered the ledger. [Download the editable draw.io diagram](../docs/calibration-impact.drawio).

## Reproduce from a checkout

From `project/`, use Lean and Lake 4.35.0 from the repository's `lean-toolchain` and a Python environment with pip. The replay requires a new output directory. These commands run on Windows PowerShell and on Linux with a `python` command.

```sh
python -m pip install -r runtime/requirements.txt
lake build case_history
lake env leanchecker AssuranceRuntime.CaseHistory
python -B runtime/demo_case_history.py ../validation/calibration-replay
```

The replay generates fresh Ed25519 role keys for each tenant and saves only public keys, signed packets, the SQLite ledger, a historical explanation and a verdict summary. All decisions and both impact queries run through the CLI in separate processes. The normalized summary can be compared as JSON with the [recorded verdicts](../evidence/case-history.json). The hashes and signer IDs in the individual receipts change with fresh keys.

To regenerate both files, put Graphviz's `dot` on your PATH and run the following from `project/`. The renderer queries both notices against a copy of the replay ledger and reads the measurement and original receipt from each affected decision's explanation. Mingrammer Diagrams generates the SVG with custom icons and workflow clusters. The draw.io export uses the same node positions and connections.

```sh
python -m pip install diagrams==0.25.1
python -B runtime/render_case_history.py ../validation/calibration-replay ../docs/calibration-impact.svg
```

From the same directory, inspect the persisted case without rerunning the generator.

```sh
python -B runtime/case_history.py ../validation/calibration-replay/history.sqlite ../validation/calibration-replay/roots.json impact north interval
python -B runtime/case_history.py ../validation/calibration-replay/history.sqlite ../validation/calibration-replay/roots.json explain north machine-10 --as-of 1
python -B runtime/case_history.py ../validation/calibration-replay/history.sqlite ../validation/calibration-replay/roots.json explain north machine-10 --as-of 8
python -B runtime/case_history.py ../validation/calibration-replay/history.sqlite ../validation/calibration-replay/roots.json impact north withdrawal
```

| Ledger sequence | Observation |
| --- | --- |
| 1–7 | Six decisions accepted across two tenants. One batch reading of 13 refused. |
| 8 | The north authority corrects the shared revision for measurement ticks 10 through 19. The exact impacted decisions are `machine-10` and `batch-19`. Each result includes the path from approval to measurement to certificate. |
| 9–11 | A new request using the corrected measurement interval, an expired approval and a substituted certificate each receive a refusal. |
| 12 | A withdrawal from tick 0 with no end adds `machine-09` and `batch-20` to the review set. The replacement revision and the other tenant remain supported. |

**Two clocks answer different questions.** Tick 10 is the effective time of the machine measurement. Ledger sequence 8 is when reviewers learned of the correction. At sequence 1 the machine decision was supported. At sequence 8 the same original decision needs review. Both explanations authenticate the original documents again, rerun the pinned executable with the notices known at the decision, and return the original checks, evidence bodies and signer IDs. The later view adds the correction and its reason. The certificate was checked at measurement time, and the approval at decision time.

## Record a review and inspect the open decisions

Each notice opens a separate review for every accepted decision returned by its impact query. At sequence 12, the withdrawal has four open decisions. At sequence 13, the fixture reviewer upholds `machine-10` for the interval correction. At sequence 14, the reviewer sets that same release aside for the withdrawal. The withdrawal then has three open decisions, `batch-19`, `machine-09` and `batch-20`. The interval still has one, `batch-19`. The replay saves both queues in `review-queues.json`.

From `project/`, compare the earlier withdrawal queue with the current one, inspect the interval queue, and retry the withdrawal disposition.

```sh
python -B runtime/case_history.py ../validation/calibration-replay/history.sqlite ../validation/calibration-replay/roots.json reviews north withdrawal --as-of 13
python -B runtime/case_history.py ../validation/calibration-replay/history.sqlite ../validation/calibration-replay/roots.json reviews north withdrawal
python -B runtime/case_history.py ../validation/calibration-replay/history.sqlite ../validation/calibration-replay/roots.json reviews north interval
python -B runtime/case_history.py ../validation/calibration-replay/history.sqlite ../validation/calibration-replay/roots.json disposition north ../validation/calibration-replay/north-review-withdrawal-machine-10.json
```

This pilot authorizes the tenant’s existing approval issuer to sign a DSSE envelope of type `application/vnd.assurance.case.disposition.v1+json`. Its payload carries `tenant`, the `notice` and `decision` IDs, their `noticeHash` and `decisionHash`, an `outcome` of `upheld` or `setAside`, and a short `reason`. Both hashes cover the complete packets in the ledger using its canonical JSON encoding. The first valid disposition is final for that tenant, notice and decision. An exact retry returns its original receipt. The queue shows the signer, reason and ledger sequence, and supports historical reads through `--as-of`.

Lean determines membership in the affected set. The runtime records the issuer’s judgment as a separate event. `explain` continues to show the original acceptance and subsequent evidence corrections. Any physical hold, release or recall requires action in the operational system.

## What Lean checks and what the replay checks

[CaseHistory.lean](AssuranceRuntime/CaseHistory.lean) proves that a receipt is returned exactly when it is among the supplied receipts, precedes or equals the supplied cutoff, belongs to the same tenant, and contains a recorded use of the revision inside the correction interval. It also proves that a later notice preserves an earlier view of applicable notices. [CaseHistoryGate.lean](CaseHistoryGate.lean) executes those definitions and constructs the dependency paths for the two fixture policies.

[The ledger](runtime/case_history.py) commits accepted paths and the decision together. Its index narrows the candidates by tenant, revision and effective interval before running Lean. [The replay](runtime/demo_case_history.py) compares every returned path with an independent Python scan of all decision records and checks the exact expected IDs. Controls cover both endpoints, other revisions and tenants, a previously refused decision, substituted evidence, expired approval, wrong signers, conflicting IDs, retries and reopening the database. A corrected historical acceptance is queued for human review in the sense that it appears in the impact query. The pilot performs no physical release, recall or reversal.

The trust boundary includes the configured tenant keys, signed measurement times and values, the host's document verification, local database integrity and the mapping from policy reads to recorded paths. A valid signature authenticates who asserted a measurement. Establishing instrument accuracy, detecting omitted field observations, protecting the ledger against privileged changes and handling key or policy migration require deployment-specific work. The demo pins one engine and one set of roots for the ledger's lifetime.
