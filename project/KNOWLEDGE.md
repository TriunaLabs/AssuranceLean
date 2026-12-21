# Which review findings can we reuse?

This example covers exact SQL matches. The [semantic transfer example](SEMANTIC-TRANSFER.md) checks the same findings against an append-only event log using observed behavior.

A research review exposed a broken guard. The guard accepted only revision 0, so it blocked Alice even though she read a fresh copy after republication. Could the prior commercial use review have the same problem?

The registry retrieves the matching transaction and its failing sequence. The receiving profile runs that sequence against its own SQLite store. Lean checks that the same step fails under the receiving claim's own meaning.

| Step | Research | Prior commercial use |
| ---: | --- | --- |
| 1 | Bob reads cohort 1 and count 12 at revision 0. | Bob reads operation 8 and an effect on build 42 at revision 0. |
| 2 | The writer republishes the same observations at revision 1. | The writer republishes the same observations at revision 1. |
| 3 | Alice reads revision 1. | Alice reads revision 1. |
| 4 | The literal guard blocks Alice's valid commit. | The literal guard blocks Alice's valid commit. |
| 5 | Bob tries to commit the stale copy. | Bob tries to commit the stale copy. |

The registry preserves the operations for [schedule 683](STRUCTURAL-REPAIRS.md) and its first failure at step 4. The host looks up schedules by operation sequence. Local trial numbers can differ. Matching requires the same workspace, protocol and exact SQL pair in a different profile.

## What crossed the boundary?

The two searches use synthetic evidence. The research claim joins a cohort and a count by run. The prior-use claim joins an operation and a build observation by transaction. A transfer is about review behavior. It cannot establish a scientific conclusion, historical commercial activity or legal eligibility.

| Result in each direction | Count | How it was checked |
| --- | ---: | --- |
| Counterexamples | 94 | Execute one imported failure sequence per rejected SQL pair. Compare the complete recovered history with the receiving profile's checked history. |
| Passing SQL pairs | 19 | Require the destination's own evidence for all 696 controlled schedules and eight live races per pair. |
| Minimum repairs | 25 | Match the faulty statements, minimum cost, changed sites and fragments, and resulting SQL. Different sources can yield identical SQL. |

The 25 repairs describe the 19 passing pairs. The registry contains **226 findings** across both profiles and **226 directional applications**. A single receiving application links one original finding to one destination finding. In this benchmark the two full profile searches run first to supply an independent comparison. The imported probes are an additional experiment. No end-to-end speedup is claimed.

For the 94 rejected pairs per profile, reconstructing the original search batches gives 963 controlled schedules and eight live races. The transfer test reruns one known failing schedule per pair, or 94 controlled executions. The 19 passing pairs still require complete destination evidence. The comparison excludes the time to check proofs and maintain the registry.

## What changes when a dependency changes?

[Knowledge](AssuranceLean/Knowledge.lean) keeps the finding separate from its current applicability. [Transfer](AssuranceLean/Transfer.lean) proves that selective refresh agrees with full evaluation when the prior state is current. Every required dependency must have current support. An empty dependency list fails closed.

Each application depends on its source catalog, the shared protocol and the destination adapter. A fourth dependency covers the destination's same-value republication behavior. It applies to the 30 failing traces that include this operation and all 19 bounded passes in that direction. The other 64 failures in that direction do not use it.

| Tick | Event | Rechecked | Active after review |
| ---: | --- | ---: | ---: |
| 10 | Admit all dependencies | 226 | 226 |
| 11 | Challenge the prior-use republication adapter | 49 | 177 |
| 12 | Challenge a different subject | 0 | 177 |
| 13 | The first challenge ends | 49 | 226 |
| 14 | Research republication support expires | 49 | 177 |
| 15 | Renew support for the same revision | 49 | 226 |
| 16 | Challenge the research source catalog | 113 | 113 |
| 17 | The source challenge ends | 113 | 226 |
| 18 | Challenge the shared protocol | 226 | 0 |
| 19 | The protocol challenge ends | 226 | 226 |
| 20 | Retire the prior-use republication revision | 49 | 177 |
| 21 | Supply a different revision | 0 | 177 |

The 49 suspended applications retain their original proofs. A new adapter revision needs its own verification and binding. No old approval silently moves to the new revision.

## Reproduce and inspect

From `project/` with the [pinned environment](RECEIPTS.md), choose a fresh output path.

```sh
python -B validate_stategraph.py ../validation/transfer-001
```

Open `knowledge/report.md`. The GitHub replay artifact includes it at `stategraph/knowledge/report.md`.

- `knowledge.sqlite` stores content-addressed findings, directional applications, an index from dependency pins to applications and the checkpoint history.
- `manifest.json` lists the links and the exact IDs touched, reopened and restored at every checkpoint.
- `KnowledgeReplay.lean` imports the sibling structural replay. The [checker](Tests/KnowledgeTransfer.lean) maps only declared expected and alternate values. It preserves event IDs, revisions, timestamps, phases, copies, receipt issuers and operations. Both profiles retain their own evidence and minimum repair proofs.
- `validation.json` contains the checked module list and artifact hashes. Keep the structural and variant directories with the registry.

The [local registry](runtime/knowledge.py) accepts facts from a trusted caller. Call `advance` on arrivals and clock boundaries inside a database transaction. A read for a later tick fails until the registry has advanced. The [benchmark](runtime/test_knowledge.py) restarts between checkpoints and exercises recovery, tamper rejection and an unrelated subject. It uses a controlled clock and synthetic facts. The [evidence worker](REVALIDATION.md) demonstrates signed ingestion separately.

Lean checks the supplied catalog, cross-profile correspondence and the replayed status changes. The host remains responsible for faithful SQL execution, the completeness of declared dependencies, authenticated input, clock delivery and protecting the local database. Hashes alone do not authenticate a writer.
