"""Build a registry from the checked structural search, then replay across profiles."""
import argparse
from contextlib import closing, redirect_stdout
from io import StringIO
from pathlib import Path

import knowledge as bank
from records import read, write, encode, digest, require
from test_structural_repairs import execute, trace
from test_transactional_review import decode


NAMES = ("research", "prior-use")
CONTRACT = "joined-review-v1"
WORKSPACE = "synthetic"


def harvest(db, directory, schedules):
    validation = read(directory / "validation.json")
    require("StructuralReplay" in validation["kernelChecked"], "missing checked structural source")
    for file, sha in validation["sha256"].items():
        require(digest((directory / file).read_bytes()) == sha, "structural evidence changed")
    evidence = validation["sha256"]
    for name in NAMES:
        data = read(directory / f"{name}.json")
        repairs = {}
        for case in data["cases"]:
            for t in case["tests"]:
                if t["edits"] in case["winners"]:
                    patch = [case["edits"][i]["sql"] for i in t["edits"]]
                    repairs.setdefault(t["trial"], []).append(dict(source=case["source"], edits=patch))
        for i, trial in enumerate(data["trials"]):
            failure = trial.get("reject")
            proof = dict(module=evidence["StructuralReplay.lean"], catalog=evidence[f"{name}.json"])
            if failure:
                operations = list(schedules[failure["schedule"]])
                finding = dict(kind="counterexample", operations=operations, **failure)
            else:
                proof["observations"] = evidence[trial["file"]]
                finding = dict(kind="bounded", repairs=repairs[i], schedules=len(schedules), live=8)
            record = dict(workspace=WORKSPACE, profile=name, contract=CONTRACT, trial=i, proof=proof,
                          sql=[trial["commit"], trial["publish"]], finding=finding)
            bank.put(db, record)


def binding(profile, role, artifact, revision=1):
    return dict(workspace=WORKSPACE, profile=profile, subject="review", predicate=role,
                source="local-replay", revision=revision, artifact=artifact)


def scenario(directory):
    adapter = digest(Path(__file__).with_name("test_transactional_review.py").read_bytes())
    pins = {"shared": binding("common", "protocol", digest((directory / "StructuralReplay.lean").read_bytes()))}
    for name in NAMES:
        pins[name+"-source"] = binding(name, "origin", digest((directory / f"{name}.json").read_bytes()))
        pins[name+"-adapter"] = binding(name, "consumer", adapter)
        pins[name+"-publication"] = binding(name, "republish", adapter)
    r, p = pins["research-publication"], pins["prior-use-publication"]
    replacement = dict(p, revision=2, artifact=digest(b"new adapter"))
    start = [("support", pin, 10, 14 if pin == r else 40) for pin in pins.values()]
    return pins, [
        (10, "Initial admission", start),
        (11, "Challenge prior-use publication", [("challenge", p, 11, 13)]),
        (12, "Unrelated claim", [("challenge", dict(p, subject="other"), 12, 30)]),
        (13, "Challenge ends", []),
        (14, "Research publication expires", []),
        (15, "Renew same research revision", [("support", r, 15, 40)]),
        (16, "Challenge research origin", [("challenge", pins["research-source"], 16, 17)]),
        (17, "Origin challenge ends", []),
        (18, "Shared protocol challenged", [("challenge", pins["shared"], 18, 19)]),
        (19, "Protocol restored", []),
        (20, "Retire prior-use publication", [("retire", p, 20, 0)]),
        (21, "Support a different revision", [("support", replacement, 21, 40)])]


def transfer(db, pins, schedules):
    links, applications = {}, []
    for target in NAMES:
        records = list(db.execute("SELECT id FROM discovery WHERE profile=? ORDER BY id DESC", (target,)))
        for dst, in records:
            local = bank.get(db, dst)
            (src, original), = bank.discover(db, WORKSPACE, CONTRACT, target, local["sql"])
            origin = original["profile"]
            require(origin != target, "self transfer")
            finding = original["finding"]
            if finding["kind"] == "counterexample":
                ops = tuple(finding["operations"])
                sid = schedules.index(ops)
                # Test the imported probe alone, without consulting target failures.
                with redirect_stdout(StringIO()):
                    observed = execute(tuple(original["sql"]), target, [ops], False)
                actual = trace(observed, 0)
                require(local["finding"]["kind"] == "counterexample" and local["finding"]["schedule"] == sid
                        and encode(actual) == encode(local["finding"]["trace"]), "target replay disagreed")
                extra = "republish" in ops
            else:
                require(finding == local["finding"], "target did not independently verify repairs")
                extra = True
            names = ["shared", origin+"-source", target+"-adapter"]
            if extra:
                names.append(target+"-publication")
            key = bank.propose(db, src, dst, [digest(encode(pins[n])) for n in names])
            pair = {origin: original["trial"], target: local["trial"]}
            link = (pair["research"], pair["prior-use"], extra)
            links[link] = links.get(link, 0)+1
            applications.append(dict(id=key, source=src, destination=dst, target=target,
                                     link=list(link), dependencies=names))
    require(all(count == 2 for count in links.values()), "asymmetric discovery")
    return sorted(links), applications


def check_release(directory):
    """Exercise live reads and new arrivals after opening the certified store."""
    manifest = read(directory / "manifest.json")
    snap = manifest["snapshots"][-1]
    pins = manifest["pins"]
    with closing(bank.connect(directory / "knowledge.sqlite")) as db:
        db.execute("BEGIN IMMEDIATE")
        ids = [a["id"] for a in manifest["applications"]]
        require(sorted(k for k in ids if bank.eligible(db, k, snap["tick"])) == snap["active"],
                "released applications differ from replay")
        key = snap["active"][0]
        require(not bank.eligible(db, key, 22), "stale clock accepted")
        impact = bank.advance(db, 22, [("challenge", pins["research-adapter"], 22, 23)],
                              {digest(encode(v)): v for v in pins.values()})
        expected = sorted(a["id"] for a in manifest["applications"] if a["target"] == "research")
        require(impact["reopened"] == expected and impact["touched"] == expected, "overbroad challenge")
        require(not bank.eligible(db, expected[0], 22), "stale binding accepted")
        clear = bank.advance(db, 23, [], {digest(encode(v)): v for v in pins.values()})
        require(clear["restored"] == expected and bank.eligible(db, expected[0], 23), "failed recovery")
        db.execute("UPDATE discovery SET body=? WHERE id=(SELECT src FROM application WHERE id=?)",
                   (b"{}", key))
        try:
            bank.eligible(db, key, 23)
        except ValueError as exc:
            require(str(exc) == "missing or modified discovery", "unexpected integrity error")
        else:
            raise ValueError("modified discovery accepted")
        db.rollback()
    print("Released registry passed restart, tick, targeted suspension, recovery and tamper controls")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--check-release", action="store_true")
    args = parser.parse_args()
    if args.check_release:
        return check_release(args.output)
    args.output.mkdir(exist_ok=False)
    path = args.output / "knowledge.sqlite"
    directory = args.source
    schedules = [tuple(map(decode, ops)) for ops in read(directory.parent / "variants" / "work.json")]
    pins, events = scenario(directory)
    with closing(bank.connect(path)) as db, db:
        harvest(db, directory, schedules)
        harvest(db, directory, schedules)
        require(db.execute("SELECT count(*) FROM discovery").fetchone()[0] == 226, "duplicate or missing entries")
    with closing(bank.connect(path)) as db, db:
        sql = read(directory / "research.json")["trials"][0]
        pair = [sql["commit"], sql["publish"]]
        require(not list(bank.discover(db, "wrong", CONTRACT, "research", pair)), "wrong scope")
        require(not list(bank.discover(db, WORKSPACE, "other", "research", pair)), "wrong contract")
        require(not list(bank.discover(db, WORKSPACE, CONTRACT, "research", pair[::-1])), "wrong SQL")
        links, applications = transfer(db, pins, schedules)
    snapshots = []
    for tick, label, arrivals in events:
        # Restart between checkpoints. Derive the worklist from the reverse index.
        with closing(bank.connect(path)) as db, db:
            checkpoint = bank.advance(db, tick, arrivals, {digest(encode(v)): v for v in pins.values()})
            require(not bank.eligible(db, applications[0]["id"], tick), "proposal leaked before verification")
            snapshots.append(dict(label=label, **checkpoint))
    write(args.output / "manifest.json", dict(pins=pins, links=links, applications=applications, snapshots=snapshots))
    print("Registry", len(links), "matched SQL pairs", len(applications), "directional applications")
    print([(s["tick"], len(s["active"]), len(s["touched"])) for s in snapshots])


if __name__ == "__main__":
    main()
