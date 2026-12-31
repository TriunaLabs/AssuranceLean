"""Durable AL-03 cursor. Only a complete, current generation can serve new reviews."""
import json
import subprocess
import time

from automatic_revalidation import Monitor, _deadline, _triggers
from documents import nat
from records import digest, encode, require

SCHEMA = """
CREATE TABLE IF NOT EXISTS evidence_work(
 scope TEXT NOT NULL REFERENCES evidence_scope(scope), number INTEGER NOT NULL,
 body BLOB NOT NULL, hash TEXT NOT NULL, attempt INTEGER NOT NULL DEFAULT 0,
 lease TEXT, until_tick INTEGER, failures INTEGER NOT NULL DEFAULT 0,
 PRIMARY KEY(scope,number));
CREATE TABLE IF NOT EXISTS evidence_attempt(
 scope TEXT NOT NULL, number INTEGER NOT NULL, attempt INTEGER NOT NULL,
 outcome TEXT NOT NULL, elapsed_ns INTEGER NOT NULL, token TEXT NOT NULL,
 PRIMARY KEY(scope,number,attempt));
CREATE TABLE IF NOT EXISTS evidence_outbox(
 scope TEXT NOT NULL, number INTEGER NOT NULL, phase TEXT NOT NULL, body BLOB NOT NULL,
 PRIMARY KEY(scope,number,phase));
"""


class SelectiveMonitor(Monitor):
    schema = SCHEMA
    max_failures = 3

    def _notice(self, number, phase, payload):
        self.db.execute("INSERT INTO evidence_outbox VALUES(?,?,?,?)",
                        (self.scope, number, phase, encode(payload)))

    def _job(self, number=None):
        sql = "SELECT body,hash,number FROM evidence_work WHERE scope=?"
        if number is None:
            row = self.db.execute(sql + " ORDER BY number DESC LIMIT 1", (self.scope,)).fetchone()
        else:
            row = self.db.execute(sql + " AND number=?", (self.scope, number)).fetchone()
        if row is None:
            return None
        data, expected, key = row
        require(digest(data) == expected, "damaged change cursor")
        job = json.loads(data)
        require(job["config"] == self.ledger.config and job["clock"] == self.clock_id
                and job["number"] == key and job["scope"] == self.scope, "wrong change cursor")
        return job

    def _tail(self, prior):
        tail = self._job() or prior
        require(tail["number"] >= prior["number"], "truncated change queue")
        if tail["number"] == prior["number"]:
            require(all(tail[k] == prior[k] for k in ("sequence", "evidenceHead", "nextDue", "tick")),
                    "cursor disagrees with published batch")
        return tail

    def _record(self, prior, events, tick, mode):
        number = prior["number"] + 1
        job = dict(scope=self.scope, number=number, sequence=len(events), tick=tick, mode=mode,
                   clock=self.clock_id, config=self.ledger.config, nextDue=_deadline(events, tick),
                   evidenceHead=events[-1]["hash"] if events else self.ledger.config)
        data = encode(job)
        self.db.execute("INSERT INTO evidence_work(scope,number,body,hash) VALUES(?,?,?,?)",
                        (self.scope, number, data, digest(data)))
        self._notice(number, "FENCED", dict(key=digest(data), sequence=len(events), tick=tick))
        return job

    def _due(self, prior, events, now):
        tail = self._tail(prior)
        require(tail["sequence"] == len(events) and
                tail["evidenceHead"] == (events[-1]["hash"] if events else self.ledger.config),
                "change cursor and evidence head disagree")
        require(now >= tail["tick"], "clock moved backwards")
        while tail["nextDue"] is not None and tail["nextDue"] <= now:
            tail = self._record(tail, events, tail["nextDue"], "deadline")
        return tail

    def on_append(self, events, new):
        # Called inside the ledger's authenticated append transaction. No Lean call here.
        prior = self._latest()
        if prior is not None:
            now = self._now()
            tail = self._due(prior, events, now)
            self._record(tail, [*events, new], now, "arrival")

    def latest(self):
        state = super().latest()
        tail = self._tail(state)
        pending = tail["number"] - state["number"]
        drift = self._drift()
        held = bool(pending or state["overdue"] or drift or state["unknown"])
        return dict(state, generation=tail["number"], pending=pending, fenced=held, changedInputs=drift,
                    ready={k: False for k in state["ready"]} if held else state["ready"])

    def _drift(self):
        policy = self.ledger.policy
        changed = policy.proofs.drift() if policy.proofs else []
        if not policy.gate.is_file() or digest(policy.gate.read_bytes()) != self.ledger.engine:
            changed.append("argument_review")
        return changed

    def stamp(self, ticket):
        state = self.latest()
        require(not state["fenced"] and ticket["head"] == state["evidenceHead"], "review fenced")
        ticket["generation"] = state["number"]

    def commit_tick(self, events, tick):
        prior = self._latest()
        require(prior is not None, "enable selective watch first")
        now = self._now()
        tail = self._due(prior, events, now)
        if tail["number"] != prior["number"]:
            # Keep any deadlines just recorded even when rejecting this use.
            self.db.commit()
            raise ValueError("review fenced pending revalidation")
        require(tick is None or tick == now, "receipt tick differs from watch clock")
        require(not self._drift(), "stale proof inputs or checker")
        return now

    def confirm(self, events, ticket, tick):
        # A transient change that was already reversed still invalidates an older ticket.
        prior = self._latest()
        require(ticket["sequence"] == prior["sequence"] and ticket["tick"] >= prior["tick"],
                "stale review generation")
        self.commit_tick(events, None)

    def _batch(self, prior, events, tick, mode, *, full=False):
        impact = {}
        if prior:
            triggers = [event for event, _ in _triggers(events, tick, mode)]
            impact = self.ledger.policy.impact(events[:prior["sequence"]], prior["tick"], events, tick, triggers)
        names = sorted(impact if prior else self.ledger.policy.rules)
        batch = super()._batch(prior, events, tick, mode, full=full, selection=names)
        lineage = dict(prior["lineage"]) if prior else {}
        changed = []
        for key in names:
            routes = batch["paths"][key][0]["supportingArguments"]
            value = digest(encode([routes, batch["assessments"][key]["bindings"]]))
            if prior and prior["ready"][key] and batch["ready"][key] and lineage[key] != value:
                changed.append(key)
            lineage[key] = value
        batch.update(impact=impact, lineage=lineage, supportChanged=changed,
                     artifacts=self.ledger.policy.artifacts(events, tick))
        batch["unknown"] = self.ledger.policy.expand(events, tick)[1]
        return batch

    def _take(self, duration):
        nat(duration)
        require(duration > 0, "empty worker lease")
        with self.db:
            self.db.execute("BEGIN IMMEDIATE")
            prior = self._latest()
            require(prior is not None, "missing baseline")
            events = self.ledger._events()
            now = self._now()
            tail = self._due(prior, events, now)
            if prior["number"] == tail["number"]:
                return None
            number = prior["number"] + 1
            job = self._job(number)
            require(job is not None, "missing pending range")
            attempt, token, until, failures = self.db.execute(
                "SELECT attempt,lease,until_tick,failures FROM evidence_work WHERE scope=? AND number=?",
                (self.scope, number)).fetchone()
            if token and now < until:
                return None
            if token:
                self._end(number, attempt, token, "LEASE_EXPIRED", 0)
                failures += 1
                if failures >= self.max_failures:
                    self.db.commit()
            require(failures < self.max_failures, "revalidation retry budget exhausted")
            attempt += 1
            until = now + duration
            nat(until)
            token = digest(encode([job, prior["number"], digest(encode(prior)), tail, attempt, until]))
            self.db.execute("UPDATE evidence_work SET attempt=?,lease=?,until_tick=? WHERE scope=? AND number=?",
                            (attempt, token, until, self.scope, number))
            return prior, events, job, tail, attempt, until, token

    def _end(self, number, attempt, token, reason, elapsed):
        self.db.execute("INSERT INTO evidence_attempt VALUES(?,?,?,?,?,?)",
                        (self.scope, number, attempt, reason, elapsed, token))
        self.db.execute("UPDATE evidence_work SET lease=NULL, until_tick=NULL, failures=failures+? "
                        "WHERE scope=? AND number=? AND lease=?",
                        (int(reason in ("FAILED", "LEASE_EXPIRED")), self.scope, number, token))

    def step(self, duration=300):
        """Reserve one cursor position, evaluate outside SQLite, then conditionally publish."""
        reserved = self._take(duration)
        if reserved is None:
            return None
        prior, events, job, tail, attempt, until, token = reserved
        number = job["number"]
        start = time.perf_counter_ns()
        error = None
        try:
            prefix = events[:job["sequence"]]
            require(job["mode"] in ("arrival", "deadline"), "unexpected job kind")
            require(job["sequence"] == prior["sequence"] + int(job["mode"] == "arrival"),
                    "nonconsecutive evidence cursor")
            if job["mode"] == "deadline":
                require(job["tick"] == prior["nextDue"], "missed boundary")
            else:
                require(job["tick"] >= prior["tick"] and
                        (prior["nextDue"] is None or prior["nextDue"] > job["tick"]), "late arrival")
            require(not self._drift(), "stale proof inputs or checker")
            batch = self._batch(prior, prefix, job["tick"], job["mode"])
            require(all(job[k] == batch[k] for k in ("evidenceHead", "nextDue", "number", "sequence")),
                    "job and evaluation disagree")
        except Exception as exc:
            error = exc

        with self.db:
            self.db.execute("BEGIN IMMEDIATE")
            current = self._latest()
            fresh = self.ledger._events()
            same_engine = not self._drift()
            now = self._now()
            head = self._due(current, fresh, now)
            row = self.db.execute("SELECT lease FROM evidence_work WHERE scope=? AND number=?",
                                  (self.scope, number)).fetchone()
            if row != (token,):
                return "SUPERSEDED"
            if now >= until:
                outcome = "LEASE_EXPIRED"
            elif head != tail or current != prior or job != self._job(number):
                outcome = "STALE"
            elif error is not None or not same_engine:
                outcome = "FAILED"
            else:
                outcome = "PUBLISHED"
                self._publish(batch)
                self._notice(number, outcome, dict(batch=digest(encode(batch)), reopened=batch["reopened"],
                                                  restored=batch["becameReady"], artifacts=batch["artifacts"],
                                                  SUPPORT_CHANGED=batch["supportChanged"]))
            self._end(number, attempt, token, outcome, time.perf_counter_ns() - start)
        if error is not None:
            raise error
        return outcome

    def enable(self):
        """First call establishes the synchronous baseline. Recover queued ranges on restart."""
        with self.db:
            self.db.execute("BEGIN IMMEDIATE")
            if self._latest() is None:
                require(self._job() is None, "missing published cursor")
                require(not self._drift(), "stale proof inputs or checker")
                return self._save(None, self.ledger._events(), self._now(), "baseline")
        while self.step() == "PUBLISHED":
            pass
        return self.latest()

    def run(self, stop, poll_seconds=1.0):
        require(poll_seconds > 0, "invalid polling interval")
        while True:
            try:
                if self._latest() is None:
                    self.enable()
                else:
                    state = self.latest()
                    if (state["pending"] or state["overdue"]) and not state["changedInputs"]:
                        self.enable()
            except (OSError, subprocess.SubprocessError, RuntimeError):
                # Only retry recorded worker failures. Integrity errors and failed
                # bootstrap have no lease and must surface to the caller.
                current = self._latest()
                if current is None:
                    raise
                row = self.db.execute("SELECT failures FROM evidence_work WHERE scope=? AND number=?",
                                      (self.scope, current["number"] + 1)).fetchone()
                if not row or not 0 < row[0] < self.max_failures:
                    raise
            if stop.wait(poll_seconds):
                return

    def audit(self):
        """Verify the original full replay and the paired outbox commitments."""
        history = super().audit()
        for batch in history[1:]:
            number = batch["number"]
            job = self._job(number)
            require(job and all(job[k] == batch[k] for k in ("number", "mode", "tick", "sequence",
                                                               "nextDue", "evidenceHead")), "bad job")
            notices = {p: json.loads(body) for p, body in self.db.execute(
                "SELECT phase,body FROM evidence_outbox WHERE scope=? AND number=?", (self.scope, number))}
            require(notices == {
                "FENCED": dict(key=digest(encode(job)), sequence=job["sequence"], tick=job["tick"]),
                "PUBLISHED": dict(batch=digest(encode(batch)), reopened=batch["reopened"],
                                  restored=batch["becameReady"], artifacts=batch["artifacts"],
                                  SUPPORT_CHANGED=batch["supportChanged"])},
                "outbox mismatch")
        return history
