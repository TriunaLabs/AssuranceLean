"""Finite identity, review lease and model custody checks. Synthetic data only."""
from itertools import combinations
from continuation import pin, one
from documents import nat, fields, label, sha
from records import require, digest


def reachable(principal, edges):
    paths = {principal: [principal]}
    pending = [principal]
    while pending:
        here = pending.pop(0)
        for node in edges.get(here, []):
            require(node[0] == principal[0], "cross-tenant identity")
            if node not in paths:
                paths[node] = [*paths[here], node]
                pending.append(node)
    return paths


def control_sets(owners):
    """Overlapping recovery sets collapse transitively for the conservative independence model."""
    result = {k: {k, *v} for k, v in owners.items()}
    for _ in range(len(result)):
        for a, b in combinations(result, 2):
            if result[a] & result[b]:
                result[a] = result[b] = result[a] | result[b]
    return {k: min(v) for k, v in result.items()}


def custody(owners, routes, complete):
    groups = control_sets(owners)
    model = dict(complete=complete, domains=sorted(set(groups.values())), routes=[])
    witnesses = []
    for name, raw, roles in routes:
        require(type(raw) is bool, "unknown right")
        keys = [groups[r] for r in roles]
        model["routes"].append(dict(raw=raw, controls=keys))
        if raw and len(set(keys)) <= 1:
            witnesses.append(name)
    valid = one("custody", model)
    known = bool(complete and groups and routes and all(r[2] for r in routes))
    require(valid == (known and not witnesses), "custody model mismatch")
    return model, dict(status=("unknown" if not known else "exposed" if witnesses else "separated"),
                       witnesses=witnesses)


def transfer(db, scope, asset, content, model, grant, authorized, tick):
    from authority import serialized
    fields(asset, "scope", "revision", "content", "location", "purpose", "owner", "parent", "replicas")
    fields(grant, "scope", "asset", "destination", "model", "action", "expiry", "budget", "copies", "nonce")
    nat(grant["expiry"])
    nat(grant["budget"])
    nat(grant["copies"])
    sha(grant["nonce"])
    require(scope == asset["scope"] == grant["scope"] and grant["asset"] == pin(asset) and
            pin(model) == grant["model"] and grant["destination"] == "local-sealed" and
            tick < grant["expiry"] and asset["content"] == digest(content), "stale asset")
    db.execute("CREATE TABLE IF NOT EXISTS asset_event(scope TEXT,nonce TEXT,asset TEXT,receipt TEXT,"
               "PRIMARY KEY(scope,nonce))")
    with serialized(db):
        used, = db.execute("SELECT count(*) FROM asset_event WHERE scope=? AND asset=?",
                           (scope, grant["asset"])).fetchone()
        request = dict(custody=model, exactGrant=authorized(scope, pin(grant)) is True,
                       observed=asset["replicas"] == ["local"], allowed=grant["action"] == "sealed-copy",
                       inferenceOnly=grant["action"] == "infer", size=len(content),
                       remaining=max(0, grant["budget"]-used*len(content)), copies=max(0, grant["copies"]-used))
        require(one("transfer", request), "transfer blocked")
        # Local dry-run destination accepts a manifest receipt only. No asset bytes leave the adapter.
        db.execute("INSERT INTO asset_event VALUES(?,?,?,?)",
                   (scope, grant["nonce"], grant["asset"], pin([grant, tick])))
        return "receipt-only"


def windows(intervals, window):
    start, end = window
    nat(start)
    nat(end)
    require(0 < end-start <= 10080 and len(intervals) <= 100, "window limit")
    for a, b in intervals:
        nat(a)
        nat(b)
        require(a < b, "bad interval")
    return sorted({i for a,b in intervals for i in range(max(start,a), min(end,b))})


def access(principal, edges, assignments, window, tick, **policy):
    nat(tick)
    paths = reachable(principal, edges)
    grants, residual, deny = [], [], False
    for row in assignments:
        require(all(type(row[k]) is bool for k in ("condition","active","deny","revoked")),
                "unknown condition")
        start, stop = row["interval"]
        nat(start)
        nat(stop)
        require(start < stop, "invalid interval")
        if row["principal"] not in paths or not row["condition"] or row["revoked"]:
            continue
        a, b = row["interval"]
        if row["deny"]:
            deny |= a <= tick < b
        elif row["active"]:
            grants.append((a,b))
            if a <= tick < b:
                residual.append(paths[row["principal"]])
    ticks = windows(grants, window)
    payload = dict(policy, now=tick, leases=[dict(start=a,stop=b) for a,b in grants],
                   window=dict(start=window[0],stop=window[1]), activated=bool(residual), denied=deny)
    allowed, union = one("access", payload)
    expected = (not deny and bool(residual) and tick in ticks and policy["coverage"] and
                policy["nativeRight"] and policy["ticket"] and policy["independent"] and
                not policy["conflict"] and len(ticks) <= policy["duration"] and len(grants) <= policy["renewals"])
    require(union == ticks and allowed == expected, "lease mismatch")
    return dict(allowed=allowed, duration=len(union), paths=residual)


def conflicts(writes, releases, persistent):
    return next(([a,b] for a in writes for b in releases if a == b or persistent and a < b), None)


def connector(pages, tenant, system, now):
    """Read-only synthetic normalized pages. No inference from display names or missing records."""
    require(system in ("Entra", "Azure", "AzureDevOps", "Ivanti") and pages, "unavailable")
    expected, rows, seen = "first", {}, set()
    for page in pages:
        fields(page, "tenant", "system", "version", "at", "until", "cursor", "next", "complete", "items")
        require(expected and expected not in seen and page["cursor"] == expected and page["version"] == "fixture/1"
                and page["tenant"] == tenant and page["system"] == system and
                page["at"] <= now < page["until"] and page["complete"] is True, "unknown coverage")
        for item in page["items"]:
            label(item["id"])
            require(item["id"] not in rows, "duplicate identity")
            rows[item["id"]] = item
        seen.add(expected)
        expected = page["next"]
    require(expected is None, "missing page")
    return rows
