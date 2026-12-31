"""Differential check of the real ArgumentPolicy adapter and compiled argument_review gate."""
from dataclasses import asdict, replace
from pathlib import Path
import sys

from arguments import ArgumentPolicy
from countermodels import INPUTS, ROWS, VARIANTS, decision
from records import digest, encode, require, write
from test_arguments import Study


def mapping(f):
    return dict(scope=asdict(f.scope), target=f.target, policy=f.policy.sha256, purpose=f.policy.purpose,
                inputs=dict(context=[p.wire() for p in (*f.fixed, f.mapping, f.coverage)],
                            direct=f.primary.wire(), backup=f.backup.wire(), confirmation=f.confirm.wire(),
                            review=f.review.wire(), veto=f.veto.wire()),
                reviewSubstitute=f.guard.wire(), limitedGuard=f.guard.wire())


def translate(f, index, row, variant):
    """Use actual fixture revisions. Absence is modeled by an unobserved source."""
    def seen(letter, pin):
        return pin if letter in row else replace(pin, source="unobserved-" + pin.source)

    tag = f"-{index}-{variant}@1"
    direct, independent, limited = f.claims[1].arguments
    parents = ("context@1" if "context" in row else "missing-context@1",)
    backup = seen("backup", f.backup)
    premises = (backup,) if variant == "skipConfirmation" else (backup, seen("confirmation", f.confirm))
    return replace(f.claims[1], name="check" + tag, mentions=(),
                   arguments=(replace(direct, name="direct" + tag, parents=parents,
                                      premises=(seen("direct", f.primary),)),
                              replace(independent, name="independent" + tag, parents=parents, premises=premises),
                              replace(limited, name="limited" + tag, parents=parents, premises=(backup,))),
                   review=f.guard if variant == "skipReview" else seen("review", f.review),
                   defeaters=() if variant == "ignoreVeto" else (seen("veto", f.veto),))


def exercise(f, profile):
    f.setup_profile(profile)
    frozen = mapping(f)
    for pin in (*f.fixed, f.coverage, f.mapping, f.primary, f.backup, f.confirm, f.review, f.guard, f.veto):
        f.put(pin, expiry=20 if pin == f.review else 100)
    events = f.ledger._events()
    parent = f.claims[0]
    missing = replace(parent, name="missing-context@1",
                      arguments=(replace(parent.arguments[0], name="unobserved@1",
                                         premises=(replace(f.fixed[0], source="absent"),)),))
    observations, manifests = [], []
    # Batching changes names only. The compiler sees the full three-route policy for each row.
    for lo in range(0, len(ROWS), 8):
        jobs = [(i, ROWS[i], k) for i in range(lo, lo + 8) for k in VARIANTS]
        claims = tuple(translate(f, *job) for job in jobs)
        policy = ArgumentPolicy(f.scope, (parent, missing, *claims), **f.options)
        manifests.append(policy.sha256)
        views = policy.evaluate(events, len(events), 10, [c.name for c in claims])
        for (index, row, variant), c in zip(jobs, claims, strict=True):
            v = views[c.name]
            ready, required, routes = decision(row, variant)
            actual = [name.split("-")[0] for name in v["routes"]]
            require((actual, v["ready"], v["action"]) == (routes, ready, "hold"),
                    f"runtime mismatch {profile} {index} {variant}")
            observations.append(dict(row=index, truth=[x in row for x in INPUTS], variant=variant,
                                     ready=v["ready"], required=required, routes=actual))
    # Replay the unmodified target across a recorded cutoff and a half-open deadline.
    history = []
    for seq, tick in [(len(events) - 1, 19), (len(events) - 1, 20), (len(events), 19)]:
        v = f.ledger.snapshot(tick, seq)[f.target]
        history.append(dict(cutoff=seq, tick=tick, ready=v["ready"], empirical=v["empirical"],
                            review=v["review"], routes=v["routes"]))
    require([h["ready"] for h in history] == [True, False, False] and
            history[1]["review"] == "expired" and history[2]["empirical"] == "contradicted",
            "deadline or journal cutoff mismatch")
    require(frozen == mapping(f), "stale mapping")
    return dict(mapping=frozen, mappingDigest=digest(encode(frozen)), batchPolicies=manifests,
                implementation=digest(f.policy.gate.read_bytes()), observations=observations, history=history)


def replay():
    result = {}
    for profile in ("research", "prior-use"):
        fixture = Study()
        try:
            result[profile] = exercise(fixture, profile)
        finally:
            fixture.doCleanups()
        print(profile, len(result[profile]["observations"]), "runtime comparisons passed", flush=True)
    return result


if __name__ == "__main__":
    write(Path(sys.argv[1]), replay())
