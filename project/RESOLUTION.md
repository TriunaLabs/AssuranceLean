# Reviewing reopened decisions

A challenge can expire without answering the question it raised. The [automatic monitor](REVALIDATION.md) tracks whether a rule has enough evidence right now. The [review queue](runtime/resolution.py) keeps each reopened decision pending until its original evidence passes, the required follow-up evidence arrives, all reopened prerequisites close and a designated reviewer signs.

The [minimum evidence planner](MINIMUM-EVIDENCE.md) searches the permitted records for each open review and its prerequisites. It also finds the smallest shared sets for the whole queue, including ties.

## Run both profiles

From `project/` use the pinned Lean toolchain and [Python environment](RECEIPTS.md). Choose a new output directory.

```sh
python -B validate_resolution.py ../validation/resolution-001
python -B runtime/demo_resolution.py ../validation/resolution-001 --verify
```

Open `report.md` for the decision table. Each row identifies the journal sequence of the inspection that made closure possible. In `ResolutionReplay.lean`, each `_closed` theorem checks a concrete decision. Its `_needs_inspection` companion removes that one follow-up record from the modeled inputs and proves both that the original policy still passes and that the closure fails. The removal is a counterfactual test. The signed journal stays intact.

The validator builds both gates, tests stale and unauthorized submissions, runs two synthetic cases, replays them read-only and kernel-checks the generated Lean module. Keep `trust.json`, `evidence.sqlite`, `report.json`, `report.md`, `ResolutionReplay.lean` and `validation.json` together. The standalone verification command reconstructs the reports and proof source from the database. Run the validator for a fresh compilation and kernel check.

## What can close a review?

Use [graph-derived obligations](OBLIGATIONS.md) to infer which failed premises need fresh checks from the original requirements. The explicit plans below provide a separate option for domain-specific follow-ups.

The [example policies](runtime/demo_resolution.py) specify illustrative obligations. The engine checks the supplied policy and lists unmet groups. A domain owner would decide which records are sufficient for an actual review.

| Reopened rule | Follow-up evidence | Review order |
| --- | --- | --- |
| `scoped-analysis@1` | Rerun with only cohort P at visit 1, excluding pooled rows | First |
| `conditional-statement-review@1` | Corrected statement traced to the new result and protocol | After scoped analysis |
| Research `alternative@1` | Backup measurement independently checked against the roster | Independent |
| `historical-practice@1` | Trace of operation 8 on build 42 with the enabled configuration | First |
| `counsel-packet-review@1` | Dated transaction record connecting the operation to entity X and site 1 | After historical practice |
| Prior-use `alternative@1` | Backup log independently reconciled to operation 8 | Independent |

The examples register the allowed renewal pins before the initial reviews. They run in new scopes of a fresh database and do not change the earlier demonstration's policy or receipts.

1. At tick 12, signed challenges reopen three decisions per profile. The additional observations arrive while the challenges still block closure.
2. At tick 15, the challenges end. Readiness returns, but every case still needs a signed disposition. Each downstream review records the digest of its prerequisite closure.
3. At tick 20, the primary observation expires. A permitted successor restores the original evidence for two decisions. The prior inspections predate the reopening. New signed inspections and reviewer approvals close the two cases.
4. At tick 30, the backup expires. Only the alternative route needs a renewed backup and a new inspection.

## Application interface

Construct `ReviewDesk(ledger, requirements, reviewer)` for a watched ledger. The requirements map each versioned decision to a list of groups of exact evidence pins. Every group needs at least one supported option. A live challenge to any option vetoes that group. A reopened rule without a configured plan remains pending. The reviewer public key must be distinct from all four evidence roles.

- `desk.queue()` catches up elapsed deadlines, reconstructs prior closures and returns outstanding reviews by rule. Each entry contains the triggering batch, scoped evidence pins, original dependency paths, unmet follow-up groups, pending prerequisites, eligibility and an exact proposal. A positive record already known at reopening appears as `predates-review`.
- Submit observations through `ledger.append`. Freshness means journal arrival strictly after the reopening cutoff and current applicability at review time. It does not by itself establish when a historical event happened.
- A reviewer signs the canonical JSON object containing `proposal` and a nonempty `reason` under the DSSE media type in `runtime/resolution.py`. The [fixture signing helper](runtime/demo_resolution.py) simulates this step with a temporary private key. The service stores public keys only.
- `desk.resolve(packet)` verifies the signature and recomputes the review under a SQLite write lock. It rejects a stale proposal, an expired interval or an unresolved prerequisite. A changed batch, even an unrelated one, requires a new proposal. An identical retry returns its original receipt. It cannot close a later reopening.
- `desk.audit()` verifies the watch history and replays the resolution receipts against their historical batches. It reports status as of the saved cursor. Use `queue()` for current time.

The queue is derived on access from durable watch batches and signed dispositions. An expired or challenged follow-up can reopen a closed review and its dependents even if the original evidence is still ready. The existing monitor's `open` list describes evidence blockers only. Cleared blockers do not authorize closure. The local implementation replays history and caches gate results in memory. It has no external notification or anchoring service.

## Assurance boundary

[Lean](AssuranceLean/Resolution.lean) characterizes closure and proves that every accepted follow-up group has active support recorded after reopening and no conflicting pin. The host authenticates signatures, derives dependencies, selects the scoped journal prefix, assigns time and supplies the approval flag. The generated proofs assume those inputs. They cannot establish observation independence, the truth of a scientific claim, commercial use or a legal defense. The examples are synthetic and no real reviewer participated.
