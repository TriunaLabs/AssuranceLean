"""Compare elaborated declaration graphs, retaining a shortest dependency path per root."""
from collections import deque
from hashlib import sha256
import argparse
import json
from pathlib import Path


def fingerprint(rows):
    """Hash Lean representations separately so a proof edit cannot masquerade as a type edit."""
    graph = {}
    for row in rows:
        node = dict(row)
        for field in ("type", "body"):
            value = node.pop(field)
            node[field + "Sha256"] = None if value is None else sha256(value.encode()).hexdigest()
        graph[node.pop("name")] = node
    return graph


def changes(before, after):
    result = {}
    for name in sorted(before.keys() | after.keys()):
        if name not in before:
            result[name] = "added"
        elif name not in after:
            result[name] = "removed"
        elif before[name]["typeSha256"] != after[name]["typeSha256"] or before[name]["kind"] != after[name]["kind"]:
            result[name] = "statement"
        elif before[name]["bodySha256"] != after[name]["bodySha256"]:
            result[name] = "proof" if after[name]["kind"] == "theorem" else "definition"
        elif before[name]["axioms"] != after[name]["axioms"]:
            result[name] = "axioms"
    return result


def paths(graph, root):
    if root not in graph:
        return {}
    found = {root: [root]}
    pending = deque([root])
    while pending:
        name = pending.popleft()
        node = graph[name]
        for dep in sorted(set(node["typeRefs"] + node["bodyRefs"])):
            if dep in graph and dep not in found:
                found[dep] = found[name] + [dep]
                pending.append(dep)
    return found


def impact(before, after, roots):
    changed = changes(before, after)
    affected = {}
    for root in roots:
        # Trace the two graphs separately. Joining removed and added edges can invent a path.
        old, new = paths(before, root), paths(after, root)
        causes = []
        for name, kind in changed.items():
            if name in old or name in new:
                causes.append(dict(change=kind, declaration=name, before=old.get(name), after=new.get(name)))
        if causes:
            affected[root] = causes
    return dict(changes=changed, affected=affected)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before", type=Path, help="JSON from #assurance_dependencies")
    parser.add_argument("after", type=Path)
    parser.add_argument("--root", action="append", help="restrict paths to a fully qualified declaration")
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    before, after = [fingerprint(json.loads(p.read_bytes())) for p in (args.before, args.after)]
    names = before.keys() | after.keys()
    roots = args.root or sorted(names)
    for root in roots:
        if root not in names:
            parser.error(f"unknown declaration {root}")
    report = impact(before, after, roots)
    with args.output.open("x", encoding="utf-8", newline="\n") as f:
        json.dump(report, f, sort_keys=True, indent=2)
        f.write("\n")
    print(f"{len(report['changes'])} changes, {len(report['affected'])} affected declarations in scope")


if __name__ == "__main__":
    main()
