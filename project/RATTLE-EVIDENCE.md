# What Rattle suggests for evidence adequacy

Review of Anthropic's public research preview on 20 December 2026. This is a source review. The local benchmark uses Lean 4.35 and the existing AssuranceLean replay tools.

## Keep the claim small enough to challenge

Anthropic's [zlib example](https://github.com/anthropics/rattle/blob/main/rattle/examples/zlib/README.md) asks three different implementations to meet one contract based on a compact reference decoder. The [Rattle guide](https://github.com/anthropics/rattle/blob/main/rattle/docs/GUIDE.md) separates specifications, implementation and proofs. A useful review starts with the reference and everything its definitions depend on.

For AssuranceLean the independent question is whether joining the two records yields the claimed pair. A generator that also supplied the expected answer could silently erase the need for a shared event in both places. The [benchmark](Tests/EvidenceAdequacy.lean) keeps `joined` independent of the [generator](AssuranceLean/EvidenceCandidates.lean) and its check evaluator. The detached-variable control deliberately breaks one side. There is then no adequate subset. The final theorem checks general agreement with the reference for each selected policy, including absent records and denied approvals.

## Identify the exact observation the proof covers

In the [Rattle compiler example](https://github.com/anthropics/rattle/blob/main/rattle/examples/exprc/README.md), the top-level theorem connects emitted code to the reference interpreter under explicit launch and output conditions. Anthropic also provides a [Lean version](https://github.com/anthropics/rattle/blob/main/x86-model/x86-demo/README.md) that identifies what is trusted when the file is written. The [threat model](https://github.com/anthropics/rattle/blob/main/rattle/docs/THREAT_MODEL.md) distinguishes a model of system calls from their external consequences. It also describes limits on progress under resource exhaustion.

The analogous boundary here is the **mapping from a signed artifact to a typed observation**. The host checks the historical journal and Lean recomputes the review gate. We then vary synthetic observations outside the signed history. Lean proves a decision about those values. No theorem yet connects the field read from an external file to the value in the probe.

| Link | Checked in this study | Still assumed |
| --- | --- | --- |
| Claim to schema | Unique source for each measure, literal values and typed joins | The claim encodes the intended statement and the source really measures that quantity. |
| Schema to records | One optional record per source, missing records, key and value comparisons | A parser gave each field the right meaning, subject and revision. Equal keys identify one event. |
| Policy to decision | Signed review replay, generated catalogue, minimum, necessity and exact agreement with the two-record reference | The extra records are current, independently captured and authentic. |
| Proof to report | Lean checks the replay and the validator audits theorem dependencies against its axiom allowlist. | Python renders the report and handles signatures. The runtime and compiler are trusted. |

Rattle [requires dependencies to propagate permitted axioms](https://github.com/anthropics/rattle/blob/main/rattle/docs/GUIDE.md). The AssuranceLean validator now invokes the existing Lean axiom audit for every generated replay theorem. External assumptions such as independent observation are a different category. A logical axiom audit cannot detect a copied observation or a biased measurement.

## Highest-value follow-up

1. **Check the evidence adapter end to end.** Bind a receipt to the claim revision, ordered schema, source artifact digests, parser version, subject, cutoff and generated policy. Test that changing a column, unit or revision invalidates the prior decision. Include the exact input bytes or a replayable reference. Aim for one theorem relating parsed inputs and the final decision to an independent specification.
2. **Test false matches inside one key space.** Two studies may both use run 1. Two merchants may both use transaction 1. Generate compound keys from the subject, issuer and event, then test collisions and multiple records on each side. Require one consistent witness across every term. Pairwise matches on different rows can otherwise pass.
3. **Track separate observation chains.** Two signed records may derive from the same upstream log. Add provenance edges and require independent capture where the claim calls for it. Reopen only the affected decisions when that common source is corrected.
4. **Report search exhaustion explicitly.** The current search is exhaustive over five generated atoms per profile. Larger schemas need an explicit work bound and an unresolved result when the search stops early. Retain the positive control and kernel replay even if an optimized solver proposes the candidates.

The first item would make the new policies usable with real evidence. A change of implementation language would leave the source mappings, independence and world assumptions to be established separately.
