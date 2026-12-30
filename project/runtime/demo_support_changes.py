"""Offline exercise. A trusted test harness supplies a fixed grant and a controlled clock.
One local insert is the whole simulated effect. No network or real authorization path.
"""
from dataclasses import dataclass

from records import digest, encode, require


@dataclass(frozen=True)
class MockGrant:
    scope: str
    generation: int
    binding: str
    until: int


def binding(principal, payload, nonce, ticket):
    return digest(encode(["mock-review", principal, payload, nonce, ticket]))


class MockReviewSink:
    """Exercise a consumed review on one watched ledger. Only the fixture issues grants."""

    def __init__(self, ledger):
        self.ledger = ledger
        ledger.db.execute("""CREATE TABLE IF NOT EXISTS mock_review_effect(
            scope TEXT, nonce TEXT, binding TEXT, generation INTEGER,
            PRIMARY KEY(scope,nonce))""")

    def consume(self, grant, principal, payload, nonce, ticket):
        ledger = self.ledger
        with ledger.db:
            ledger.db.execute("BEGIN IMMEDIATE")
            events = ledger._events()
            watch = ledger.monitor
            require(watch._latest() is not None, "unwatched scope")
            now = watch.commit_tick(events, None)
            batch = watch._latest()
            if (grant.scope != ledger.scope or grant.generation != batch["number"]
                    or now >= grant.until or grant.binding != binding(principal, payload, nonce, ticket)):
                return False
            current = ledger._receipt(ticket["rule"], now, events)
            if (ticket["tick"] > now or not current["result"]["ready"] or current["result"].get("action") == "hold"
                    or encode(dict(current, tick=ticket["tick"])) != encode(ticket)):
                return False
            # The nonce check and the effect are one SQLite operation.
            insert = ledger.db.execute(
                "INSERT INTO mock_review_effect VALUES(?,?,?,?) ON CONFLICT(scope,nonce) DO NOTHING",
                (ledger.scope, nonce, grant.binding, batch["number"]))
            return insert.rowcount == 1
