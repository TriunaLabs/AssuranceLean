# Compose two contracts at a report handoff

An author delegates a read of one tenant’s report to a reviewer. The issuer and reader are separate Lake packages. Each depends only on the shared AssuranceLean project. The integration package imports their public contracts and consumes the exact grant and issue time returned by the issuer. [Interactive tutorial](https://triunalabs.github.io/AssuranceLean/#composition)

| Contract | What its proof establishes | External premise |
| --- | --- | --- |
| [Issuer](issuer/ReportIssuer.lean) | An accepted delivery contains the requested child grant. The actor holds the parent grant, can delegate, and issues an active child within the parent’s tenant, resource, action and time bounds. | An authenticated parent grant at issue time. |
| [Reader](reviewer/ReportReader.lean) | A successful open uses a read-only grant, at or after delivery, for the correct holder, tenant, resource and time. Its revocation record reports the grant active. | A current revocation snapshot for the exact delivered grant at open time. |

The underlying delegation and open contracts were introduced in separate changes. These packages reuse their checked theorems and build separately. Both packages and the integration example are maintained in this repository. Independent adoption by another organization is an open milestone. [Delegation contract](https://github.com/TriunaLabs/AssuranceLean/commit/0949e43) · [Reviewer contract](https://github.com/TriunaLabs/AssuranceLean/commit/ef4b225)

## Read the combined proof

`AssuranceLib.Composition.compose_ok_iff` characterizes successful composition for arbitrary stages. Every required premise from both packages must be declared and supported. There must be an intermediate output meeting both stage specifications. The disjoint sum keeps premise identities from the two authors distinct. The composer checks the issuer’s requirements first, then the reader’s, and reports the first problem. [Reusable rule](../../project/AssuranceLib/Composition.lean)

`ReportComposition.opened_iff` independently names the two required premises and states the concrete end-to-end policy in terms of the original grants. It holds in both directions. `opened_within_parent` then proves every successful modeled read was covered by the original parent’s authority at the time of the read. `cannot_drop_snapshot` and `cannot_widen_authority` prove refusal for arbitrary requests with those defects. [Combined theorems](ReportComposition.lean)

## Replay the controls

From the repository root, with Python 3.11+ and Lean/Lake 4.35.0 available, run:

```sh
python -B examples/contract-composition/validate.py
```

The driver builds and kernel-checks each package in its own directory, audits the combined theorems’ axioms, then runs the executable and compares all 13 outcomes with the tutorial data. The hosted research preview saves its output in `composition.log`. To inspect the compiled cases separately, run `lake exe composition_controls` inside `examples/contract-composition/`.

| Mutation | Outcome |
| --- | --- |
| Parent can delegate and read until 30. Reviewer receives read until 24 and opens at 15. | Opened. |
| Drop either premise from the deployment declaration while its evidence is valid. | Composition refused. The result names the omitted premise. |
| Keep both declarations, lose either record, or use an expired or wrong-tenant snapshot. | Needs review. The result names the premise and evidence failure. |
| Add write authority or extend the child expiry to 31. | Issuer refused. |
| Add onward delegation, which the parent is entitled to delegate. | Reviewer refused the broader grant. |
| Present a revoked grant, change reviewer, or attempt to open before issue. | Reviewer refused. |

The controls also compile a deliberately weakened reader contract that removes its own snapshot requirement. With that mutation the generic composer can open the report despite the omission. The control exhibits the counterexample to the named combined policy. A reviewer must verify each component’s declared assumptions against the product requirement. [Control source](Controls.lean)

This replay models one handoff and one read, using typed synthetic evidence admitted by the host. A deployed reader must authenticate the actor and evidence, obtain current revocation state and enforce the decision at the actual read. The original parent’s authority bounds are checked at issue and carried through the proof. Propagation of a subsequent parent revocation requires its own policy.
