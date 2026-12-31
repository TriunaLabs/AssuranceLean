"""Private optional development replay. Freeze before scoring. Keep the output directory private."""
import argparse
from collections import Counter
import hashlib
import json
import math
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

worker = Path(__file__).with_name("numerical.py").resolve()


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def require(ok):
    if not ok:
        raise ValueError("benchmark integrity check failed")


def read(p):
    rows = [json.loads(x) for x in p.read_bytes().splitlines()]
    require(len(rows) == len(set(x["id"] for x in rows)) == 174)
    return {x["id"]: x for x in rows}


def inventory(root):
    papers = read(root / "papers.jsonl")
    tasks = read(root / "tasks.jsonl")
    require(tasks.keys() == papers.keys())
    dois = {v["doi"].strip().lower().removeprefix("https://doi.org/").removeprefix("doi:")
            for v in papers.values()}
    require(len(dois) == 174 and all(s.startswith("10.") for s in dois))
    require(all(t["paper"] == papers[k]["paper"] and t["paper"].lower() == "doi:"+papers[k]["doi"].lower()
                for k,t in tasks.items()))
    return tasks


def predict(tasks):
    with TemporaryDirectory() as temp:
        data = [[t["operation"], t["operands"]] for t in tasks.values()]
        raw = subprocess.check_output([sys.executable, "-I", "-B", worker], cwd=temp,
                                      input=json.dumps(data).encode(), timeout=120)
    return dict(zip(tasks, json.loads(raw), strict=True))


def same(a, b):
    if isinstance(b, dict):
        return isinstance(a, dict) and a.keys() == b.keys() and all(same(a[k],b[k]) for k in a)
    if isinstance(b, list):
        return isinstance(a,list) and len(a)==len(b) and all(same(x,y) for x,y in zip(a,b))
    if isinstance(b,float):
        return type(a) in (int,float) and math.isclose(a,b,rel_tol=1e-8,abs_tol=0)
    return type(a) is type(b) and a == b


def run(action, root, path):
    if action == "freeze":
        tasks = inventory(root)
        values = predict(tasks)
        reverse = {str(i):dict(tasks[k], id=str(i), paper="alias") for i,k in enumerate(reversed(tasks))}
        require(list(predict(reverse).values()) == list(reversed(values.values())))
        with path.open("xb") as f:
            f.write(json.dumps(dict(worker=sha(worker), tasks=sha(root/"tasks.jsonl"), values=values),
                               sort_keys=True, allow_nan=False).encode())
        print("Frozen",sha(path))
        return
    require(sha(path) == action)
    manifest = json.loads((root/"SHA256.json").read_bytes())
    require(len(manifest)==72 and all((root/k).resolve().is_relative_to(root.resolve()) and
                                      sha(root/k)==v for k,v in manifest.items()))
    frozen = json.loads(path.read_bytes())
    require(frozen["tasks"] == sha(root/"bench/input/tasks.jsonl") and frozen["worker"] == sha(worker))
    tasks = inventory(root/"bench/input")
    targets = read(root/"bench/review/targets.jsonl")
    values = frozen["values"]
    require(values.keys()==targets.keys()==tasks.keys())
    errors, held = Counter(), Counter()
    for k, value in values.items():
        if not same(value,targets[k]["expected"]):
            errors[tasks[k]["operation"]] += 1
        if isinstance(value,dict):
            if "reason" in value:
                held[value["reason"]] += 1
            elif "repeat_p" in value and value["original_p"] is None and value["repeat_p"] is None:
                held["no comparable statistics"] += 1
    print(json.dumps(dict(manifest=len(manifest), distinct=len(tasks), mismatches=errors,
                          abstain=held, freeze=action, worker=sha(worker))))
    require(not errors)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("action", help="freeze or the previously recorded SHA-256 of the frozen output")
    p.add_argument("root",type=Path,help="bench/input for freeze, package directory for scoring")
    p.add_argument("path",type=Path,help="private output file")
    run(**vars(p.parse_args()))
