"""Durable, scoped decision changes. A writer handles arrivals and a worker handles time."""
import json
import time

from documents import label, nat
from records import digest, encode, require

WATCH_SCHEMA = """
CREATE TABLE IF NOT EXISTS evidence_watch(
 scope TEXT PRIMARY KEY REFERENCES evidence_scope(scope), number INTEGER NOT NULL, head TEXT NOT NULL);
CREATE TABLE IF NOT EXISTS evidence_batch(
 scope TEXT NOT NULL REFERENCES evidence_scope(scope), number INTEGER NOT NULL,
 body BLOB NOT NULL, PRIMARY KEY(scope,number));
"""


def _unix():
    return int(time.time())


def _deadline(events, tick):
    return min((e[field] for e in events for field in ("start", "expiry")
                if field in e and e[field] > tick), default=None)


def _triggers(events, tick, mode):
    if mode == "baseline":
        return []
    if mode == "arrival":
        return [(events[-1], "arrival")]
    return [(e, field) for e in events for field in ("start", "expiry") if e.get(field) == tick]


def _explain(view):
    paths = [dict(path=g["path"], alternatives=[
        dict(source=a["pin"]["source"], predicate=a["pin"]["predicate"], revision=a["pin"]["revision"],
             state=a["state"], records=[e["seq"] for e in a["records"]]) for a in g["alternatives"]])
            for g in view["groups"]]
    if paths and "supportingArguments" in view["groups"][0]:
        paths[0]["supportingArguments"] = view["groups"][0]["supportingArguments"]
    return paths


def support_mask(groups):
    """Positions identify exact scoped pins under the fixed policy, as in Lean supportMask."""
    if groups and "supportingArguments" in groups[0]:
        return groups[0]["supportingArguments"]
    return [[a["state"] == "supported" for a in g["alternatives"]] for g in groups]


class Monitor:
    """One durable watch per ledger scope. All updates share the writer transaction."""

    def __init__(self, ledger, clock, clock_id):
        self.ledger = ledger
        self.db = ledger.db
        self.scope = ledger.scope
        self.clock = _unix if clock is None else clock
        self.clock_id = "unix-seconds" if clock is None else clock_id
        require((clock is None and clock_id is None) or
                (callable(clock) and clock_id and clock_id != "unix-seconds"), "custom clock needs a distinct name")
        label(self.clock_id)

    def _now(self):
        tick = self.clock()
        nat(tick)
        return tick

    def _latest(self):
        row = self.db.execute(
            "SELECT w.number,w.head,b.body FROM evidence_watch w LEFT JOIN evidence_batch b "
            "ON (w.scope,w.number)=(b.scope,b.number) WHERE w.scope=?", (self.scope,)).fetchone()
        if row is None:
            require(self.db.execute("SELECT 1 FROM evidence_batch WHERE scope=? LIMIT 1",
                                    (self.scope,)).fetchone() is None, "missing watch cursor")
            return None
        number, head, body = row
        require(body and digest(body) == head, "damaged watch cursor")
        batch = json.loads(body)
        require(batch["number"] == number and batch["config"] == self.ledger.config, "wrong watch cursor")
        require(batch["clock"] == self.clock_id, "watch clock mismatch")
        return batch

    def latest(self):
        """Read the last durable state without triggering any work. Check overdue before displaying it."""
        self.ledger.check_scope()
        batch = self._latest()
        require(batch is not None, "watch not enabled")
        now = self._now()
        require(now >= batch["tick"], "clock moved backwards")
        return dict(batch, overdue=batch["nextDue"] is not None and batch["nextDue"] <= now)

    def _batch(self, prior, events, tick, mode, *, full=False, selection=None):
        triggers = _triggers(events, tick, mode)
        names = selection
        if names is None:
            names = self.ledger._affected(e for e, _ in triggers) if prior else sorted(self.ledger.policy.rules)
        views = self.ledger._evaluate(events, tick, sorted(self.ledger.policy.rules) if full else names)
        before = prior["ready"] if prior else {}
        ready = before | {name: v["ready"] for name, v in views.items()}
        reopened = sorted(n for n in before if before[n] and not ready[n])
        available = sorted(n for n in before if not before[n] and ready[n])
        pending = set(prior["open"]) if prior else set()
        batch = dict(number=prior["number"] + 1 if prior else 0,
                    previous=digest(encode(prior)) if prior else self.ledger.config,
                    config=self.ledger.config, clock=self.clock_id, tick=tick, sequence=len(events),
                    evidenceHead=events[-1]["hash"] if events else self.ledger.config,
                    nextDue=_deadline(events, tick), mode=mode,
                    causes=[dict(id=e["id"], seq=e["seq"], kind=e["kind"], field=field,
                                 reason=e.get("reason"), pin=e["pin"]) for e, field in triggers],
                    rechecked=names, reopened=reopened, becameReady=available,
                    open=sorted((pending | set(reopened)) - set(available)), ready=ready,
                    paths={n: _explain(views[n]) for n in names})
        if self.ledger.manifest is not None:
            batch["assessments"] = {n: {k: v for k, v in views[n].items() if k != "groups"} for n in names}
            for cause in batch["causes"]:
                cause.pop("reason", None)
        return batch

    def _save(self, prior, events, tick, mode):
        batch = self._batch(prior, events, tick, mode)
        return self._publish(batch)

    def _publish(self, batch):
        body = encode(batch)
        self.db.execute("INSERT INTO evidence_batch VALUES(?,?,?)", (self.scope, batch["number"], body))
        self.db.execute("INSERT INTO evidence_watch VALUES(?,?,?) ON CONFLICT(scope) DO UPDATE "
                        "SET number=excluded.number,head=excluded.head", (self.scope, batch["number"], digest(body)))
        return batch

    def _advance(self, prior, events, now):
        require(prior["sequence"] == len(events) and
                prior["evidenceHead"] == (events[-1]["hash"] if events else self.ledger.config),
                "watch and journal disagree")
        require(now >= prior["tick"], "clock moved backwards")
        while prior["nextDue"] is not None and prior["nextDue"] <= now:
            prior = self._save(prior, events, prior["nextDue"], "deadline")
        return prior

    def on_append(self, events, new):
        """Called inside Ledger.append. A boundary at the arrival tick precedes the new knowledge."""
        prior = self._latest()
        if prior is not None:
            now = self._now()
            prior = self._advance(prior, events, now)
            self._save(prior, [*events, new], now, "arrival")

    def commit_tick(self, events, tick):
        """Historical reads remain available, but new receipts must use the watched clock."""
        prior = self._latest()
        if prior is None:
            nat(tick)
            return tick
        now = self._now()
        if tick is not None:
            nat(tick)
            require(tick == now, "receipt tick differs from watch clock")
        self._advance(prior, events, now)
        return now

    def enable(self):
        """Establish a baseline once. On restart, visit every elapsed boundary in order."""
        with self.db:
            self.db.execute("BEGIN IMMEDIATE")
            prior = self._latest()
            events = self.ledger._events()
            now = self._now()
            if prior is None:
                return self._save(None, events, now, "baseline")
            return self._advance(prior, events, now)

    def run(self, stop, poll_seconds=1.0):
        """Blocking worker. Own the SQLite connection on this thread and stop with threading.Event."""
        require(poll_seconds > 0, "invalid poll interval")
        self.enable()
        while not stop.is_set():
            state = self.latest()
            if state["overdue"]:
                self.enable()
                continue
            due = state["nextDue"]
            delay = poll_seconds if due is None else min(poll_seconds, max(0, due - self._now()))
            stop.wait(delay)

    def support_changes(self):
        """Recover changed support for still-ready decisions from the audited watch history.

        Keep the previous evaluation per rule. An unrelated batch can intervene between
        evaluations. This projection leaves stored batch bytes and historical receipts intact.
        """
        previous = {}
        changes = []
        for batch in self.audit():
            for name, paths in batch["paths"].items():
                ready = batch["ready"][name]
                old_ready, old_paths = previous.get(name, (False, []))
                if old_ready and ready and support_mask(old_paths) != support_mask(paths):
                    changes.append(dict(rule=name, number=batch["number"], tick=batch["tick"],
                                        sequence=batch["sequence"], before=old_paths, after=paths))
                previous[name] = ready, paths
        return changes

    def audit(self):
        """Read-only reconstruction with full Lean evaluations, including rules the index skipped."""
        with self.db:
            self.db.execute("BEGIN")
            last = self._latest()
            require(last is not None, "watch not enabled")
            events = self.ledger._events()
            history = []
            prior = None
            rows = self.db.execute("SELECT number,body FROM evidence_batch WHERE scope=? ORDER BY number",
                                   (self.scope,))
            for number, data in rows:
                batch = json.loads(data)
                seq, tick = batch["sequence"], batch["tick"]
                nat(tick)
                nat(seq)
                require(seq <= len(events) and number == len(history), "invalid batch position")
                if prior is None:
                    mode = "baseline"
                else:
                    require(tick >= prior["tick"], "out-of-order revalidation")
                    if prior["nextDue"] is not None and prior["nextDue"] <= tick:
                        mode = "deadline"
                        require(tick == prior["nextDue"] and seq == prior["sequence"], "missed deadline")
                    else:
                        mode = "arrival"
                        require(seq == prior["sequence"] + 1, "missed arrival")
                expected = self._batch(prior, events[:seq], tick, mode, full=True)
                require(encode(expected) == data, "automatic revalidation differs from full replay")
                history.append(batch)
                prior = batch
            require(prior == last and last["sequence"] == len(events), "incomplete watch history")
            return history
