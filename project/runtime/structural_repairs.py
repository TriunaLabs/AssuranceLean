"""Derive local SQL edits from failed transitions, relational keys and Python bindings."""
import ast
import inspect
import re
import sqlite3
from textwrap import dedent

from records import require
from transactional_review import ReviewStore, SCHEMA


def schema():
    db = sqlite3.connect(":memory:")
    try:
        db.executescript(SCHEMA)
        tables = [t for t, in db.execute("SELECT name FROM sqlite_schema WHERE type='table'")]
        return {t: dict(columns=[r[1] for r in db.execute(f"PRAGMA table_info({t})")],
                        key=[r[1] for r in db.execute(f"PRAGMA table_info({t})") if r[5]],
                        references={(r[2], r[4]): r[3] for r in db.execute(f"PRAGMA foreign_key_list({t})")})
                for t in tables}
    finally:
        db.close()


def arguments(method, table):
    """Find named locals supplied to the update, even when a slot is unused."""
    tree = ast.parse(dedent(inspect.getsource(method)))
    bindings, = [call.args[1].elts for call in ast.walk(tree)
                 if isinstance(call, ast.Call) and len(call.args) == 2
                 and isinstance(call.func, ast.Attribute) and call.func.attr == "execute"
                 and isinstance(call.args[0], ast.Constant)
                 and call.args[0].value.startswith(f"UPDATE {table} SET ")
                 and isinstance(call.args[1], ast.Tuple)]
    return {node.id: i for i, node in enumerate(bindings, 1) if isinstance(node, ast.Name)}


def parse(commit, publish):
    """Only the review store's INSERT SELECT with upsert and numbered UPDATE."""
    m = re.fullmatch(
        r"INSERT INTO (\w+) SELECT ([\w.,]+) FROM (\w+) (\w+) JOIN (\w+) (\w+) "
        r"ON ([\w.= ]+) WHERE ([\w.=?' ]+) ON CONFLICT\((\w+)\) DO (NOTHING|UPDATE SET [\w.,=]+)",
        commit)
    u = re.fullmatch(r"UPDATE (\w+) SET ([\w=?,]+)( WHERE \w+=\?\d*)", publish)
    require(m and u and m[3] == u[1], "unrecognized review statement pair")
    conflict = f" ON CONFLICT({m[9]}) DO "
    return m, u, [commit[:m.start(10)].removesuffix(conflict), conflict, m[10], publish[:u.start(3)], u[3]]


def render(parts, edits):
    insert, conflict, action, update, where = parts
    for edit in edits:
        fragment = edit["sql"]
        if edit["site"] == "predicate":
            insert += " AND " + fragment
        elif edit["site"] == "conflict":
            action = fragment
        elif edit["site"] == "assignment":
            update += "," + fragment
        else:
            raise ValueError("unknown edit site")
    return insert + conflict + action, update + where


def derive(commit, publish, history, failures, tables):
    m, u, parts = parse(commit, publish)
    receipt, projection, head, h, copy, k, join, filters, key, action = m.groups()
    columns = dict(zip(tables[receipt]["columns"], projection.split(","), strict=True))
    require(tables[receipt]["key"] == [key] and columns[key] == f"{h}.{key}", "unexpected receipt key")
    left, right = tables[head]["references"], tables[copy]["references"]
    guards = join + " AND " + filters
    origins = {}
    for sid, (step, fault) in failures.items():
        edge = history["runs"][int(sid)]["edges"][step-1]
        a, op, b = history["edges"][edge]
        before, after = history["states"][a], history["states"][b]
        origins.setdefault(fault, (dict(schedule=int(sid), step=step, fault=fault), before, op, after))
    result = []

    def add(site, sql, reason):
        result.append(dict(site=site, sql=sql, reason=reason, witness=witness))

    for fault, (witness, before, op, after) in sorted(origins.items()):
        if fault == "stale":
            require(op.endswith(".commit") and after["receipt"][1] != after["revision"], "not stale")
            for ref in sorted(left.keys() & right.keys()):
                a, b = f"{h}.{left[ref]}", f"{k}.{right[ref]}"
                if b in columns.values() and f"{a}={b}" not in guards:
                    add("predicate", f"{a}={b}", f"Both columns reference {ref[0]}.{ref[1]}")
                    # A competing literal learned from the stale copy. A fresh
                    # read of a later revision can refute this apparent fix.
                    add("predicate", f"{a}={int(after['receipt'][1])}", "Restrict the head to the observed copy value")
        elif fault == "overwritten":
            require(op.endswith(".commit") and before["receipt"] != after["receipt"], "not replaced")
            if action.startswith("UPDATE SET "):
                add("conflict", "NOTHING", f"Do not update the existing {receipt} row")
            add("predicate", f"NOT EXISTS (SELECT 1 FROM {receipt} r WHERE r.{key}={columns[key]})",
                f"Exclude occupied {receipt} primary keys")
            initial = history["states"][0]
            for col in sorted(set(before) & set(tables[head]["columns"])):
                old, new = initial[col], before[col]
                if isinstance(old, str) and old != new and f"{h}.{col}=" not in guards:
                    require(re.fullmatch(r"\w+", old) and re.fullmatch(r"\w+", new), "unexpected state literal")
                    add("predicate", f"{h}.{col}='{old}'", "Require the initial state before issuance")
                    add("predicate", f"{h}.{col}<>'{new}'", "Exclude the state observed before replacement")
        elif fault == "unsupported":
            require("." not in op and after["phase"] == "approved", "not a publication failure")
            used = {int(i) for i in re.findall(r"\?(\d+)", publish)}
            written = {term.split("=")[0] for term in u[2].split(",")}
            for col, pos in arguments(ReviewStore.publish, head).items():
                if col in tables[head]["columns"] and col in after and col not in written and pos not in used:
                    add("assignment", f"{col}=?{pos}", f"Persist the unused {col} binding during {op}")
        else:
            raise ValueError("unknown failed requirement")
    require({e["witness"]["fault"] for e in result} == set(origins), "unexplained failure")
    require(render(parts, []) == (commit, publish), "lossy parse")
    return parts, result
