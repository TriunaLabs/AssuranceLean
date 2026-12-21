"""Generate SQLite statement variants and exercise only fresh synthetic databases."""
import argparse
import ast
from contextlib import contextmanager
from dataclasses import asdict, dataclass
import inspect
from itertools import product
from pathlib import Path
import tempfile
from textwrap import dedent

from records import digest, encode, read, require
from test_transactional_review import PROFILES, WRITERS, decode, profile, recover, run
from transactional_review import ReviewStore, connect


def statement(method, start):
    """Fail closed if the actual store no longer has the expected SQL shape."""
    tree = ast.parse(dedent(inspect.getsource(method)))
    sql, = [n.value for n in ast.walk(tree) if isinstance(n, ast.Constant)
            and isinstance(n.value, str) and n.value.startswith(start)]
    return sql


INSERT = statement(ReviewStore.commit, "INSERT INTO tx_receipt")
PUBLISH = statement(ReviewStore.publish, "UPDATE tx_case SET")
WRITER_PROGRAMS = WRITERS + [("republish",)]


@dataclass(frozen=True)
class Plan:
    revision: bool
    pending: bool
    preserve: bool
    atomic: bool

    def statements(self):
        sql = INSERT
        if not self.revision:
            sql = sql.replace(" AND c.current=k.revision", "")
        if not self.pending:
            sql = sql.replace(" AND c.phase='pending'", "")
        if not self.preserve:
            sql = sql.replace("DO NOTHING",
                              "DO UPDATE SET actor=excluded.actor,revision=excluded.revision")
        # Keep the three parameters but defer the phase change to notify.
        publish = PUBLISH if self.atomic else "UPDATE tx_case SET current=?1 WHERE id=?3"
        return {INSERT: sql, PUBLISH: publish}


class Worker:
    """Intercept exactly two SQL statements. All transactions and other operations
    still use the original store, the normal schema and independent connections."""
    def __init__(self, db, statements):
        self.db = db
        self.statements = statements

    def __getattr__(self, name):
        return getattr(self.db, name)

    def execute(self, sql, *args):
        return self.db.execute(self.statements.get(sql, sql), *args)


def experiment(plan, schedules, scopes):
    statements = plan.statements()
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / "synthetic.sqlite"

        @contextmanager
        def connection(target):
            require(target == path, "experiment must use its private database")
            with connect(path) as db:
                yield Worker(db, statements)

        runs = run(path, schedules, scopes, connection=connection,
                   writers=WRITER_PROGRAMS, rounds=1)
        profiles = recover(path, runs, schedules, scopes)
        return dict(plan=asdict(plan), commit=statements[INSERT], publish=statements[PUBLISH],
                    profiles=profiles, databaseSha256=digest(path.read_bytes()))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    schedules = [tuple(map(decode, ops)) for ops in read(args.work)]
    require(len(schedules) == len(set(schedules)) == 696, "incomplete workload")
    plans = [Plan(*flags) for flags in product((True, False), repeat=4)]
    require(len({tuple(p.statements().values()) for p in plans}) == 16, "duplicate SQL generated")
    require(list(plans[0].statements().values()) == [INSERT, PUBLISH], "control is not the store")
    args.output.mkdir(parents=True, exist_ok=False)
    scopes = {name: profile(name)[0].scope for name in PROFILES}
    for i, plan in enumerate(plans):
        print(f"Testing SQL {i:02d}", plan, flush=True)
        result = experiment(plan, schedules, scopes)
        (args.output / f"sql-{i:02d}.json").write_bytes(encode(result))


if __name__ == "__main__":
    main()
