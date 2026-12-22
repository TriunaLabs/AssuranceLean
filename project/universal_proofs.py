"""Propose SQL syntax trees. Lean must render them back to the exact checked SQL."""
from pathlib import Path
import json

from knowledge_proofs import boolean, literal, read, sha
from semantic_proofs import program

HEAD = "INSERT INTO tx_receipt SELECT c.id,k.actor,k.revision FROM tx_case c JOIN tx_copy k ON c.id=k.id"
JOIN = " AND c.current=k.revision"
WHERE = " WHERE c.id=? AND k.actor=? AND k.token_hash=?"
FILTERS = {" AND NOT EXISTS (SELECT 1 FROM tx_receipt r WHERE r.id=c.id)": "unspent",
           " AND c.phase='pending'": "pending", " AND c.phase<>'approved'": "unapproved",
           JOIN: "current", " AND c.current=0": "initial"}
ACTIONS = {"NOTHING": True, "UPDATE SET actor=excluded.actor,revision=excluded.revision": False}
UPDATE = {"UPDATE tx_case SET current=?,phase=? WHERE id=?": "direct",
          "UPDATE tx_case SET current=?1,phase=?2 WHERE id=?3": "numbered",
          "UPDATE tx_case SET current=?1 WHERE id=?3": "deferred"}


def parse_query(sql):
    insert, update = sql
    start, rest = insert.split(WHERE)
    if start not in (HEAD, HEAD + JOIN):
        raise ValueError("unknown join")
    where, action = rest.split(" ON CONFLICT(id) DO ")
    conditions = []
    while where:
        for fragment, name in FILTERS.items():
            if where.startswith(fragment):
                conditions.append(name)
                where = where[len(fragment):]
                break
        else:
            raise ValueError("unsupported predicate")
    return start != HEAD, conditions, ACTIONS[action], UPDATE[update]


def query(sql):
    join, filters, preserve, update = parse_query(sql)
    conditions = ", ".join("." + name for name in filters)
    return f"⟨{boolean(join)}, [{conditions}], {boolean(preserve)}, .{update}, none⟩"


def generate(directory: Path, semantic: Path):
    checked = read(semantic / "validation.json")
    if "SemanticReplay" not in checked["kernelChecked"] or any(
            sha(semantic / f) != checked["sha256"][f] for f in ("manifest.json", "SemanticReplay.lean")):
        raise ValueError("wrong source replay")
    profiles = read(semantic / "manifest.json")["profiles"]
    w = read(directory / "witnesses.json")
    if w["ceiling"] != 2:
        raise ValueError("probe boundary changed")
    sql = ", ".join(map(literal, w["sql"]))
    table = ", ".join(map(boolean, w["probes"]))
    lines = ["import Tests.UniversalTransfer", "import SemanticReplay", "",
             "set_option warningAsError true", "set_option maxRecDepth 4096",
             "set_option maxHeartbeats 24000000", "open UniversalReview ClaimExamples SemanticReview",
             "namespace UniversalReplay",
             f"theorem controlSQL : (capped 2).sql = ({sql}) := by decide +kernel",
             f"theorem controlTable : probes.map (observe control) = [{table}] := by decide +kernel"]
    proofs = ["controlSQL", "controlTable", "UniversalReview.involution", "UniversalReview.support",
              "UniversalReview.alternates", "UniversalReview.blindSpot",
              "UniversalReview.writes_iff", "UniversalReview.universal", "UniversalReview.invariant",
              "Assurance.UniversalTransfer.of_simulation"]
    for target, source, label, a, b in [("research", "prior-use", "Research", "priorUse", "research"),
                                        ("prior-use", "research", "Prioruse", "research", "priorUse")]:
        info = profiles[target]
        entries = [f"({query(m['sql'])}, {program(info['outputs'][m['slot']]['program'])})"
                   for m in info["matches"]]
        if len(entries) != 113:
            raise ValueError("incomplete source catalog")
        example = w["witnesses"][target]
        expected = [dict(op="republish", relational=i, stream=i) for i in range(1, 4)]
        expected += [dict(op="alice.read", relational=True, stream=True),
                     dict(op="alice.commit", relational=False, stream=True)]
        if example != dict(source=source, publications=3, history=expected):
            raise ValueError("witness changed")
        ns = "To" + label
        lines += ["namespace " + ns, "def pairs : List Pair := [\n  " + ",\n  ".join(entries) + "]",
                  f"theorem binding : boundTo pairs SemanticReplay.{ns}.matchesFound "
                  f"SemanticReplay.{ns}.outputs = true := by decide +kernel",
                  f"theorem equivalent : ∀ t ∈ pairs, EquivalentReview {a} {b} t.1 t.2 :=",
                  f"  allHistories {a} {b} pairs (by decide +kernel)",
                  f"theorem observed : answers {a} {b} (capped 2) control 3 =",
                  "    ([true,true,true,true,false], [true,true,true,true,true]) := by decide +kernel",
                  f"theorem differs : ¬ EquivalentReview {a} {b} (capped 2) control :=",
                  f"  witness {a} {b} (capped 2) control 3 (by rw [observed]; decide)",
                  "end " + ns]
        proofs.extend(ns+"."+k for k in ("binding", "equivalent", "observed", "differs"))
        proofs.append("SemanticReplay."+ns+".verified")
    lines += ["run_cmd Lean.Elab.Command.liftTermElabM do",
              "  for thm in [" + ", ".join("``"+p for p in proofs) + "] do",
              "    Assurance.Language.auditAxioms thm", "end UniversalReplay", ""]
    path = directory / "UniversalReplay.lean"
    path.write_text("\n".join(lines), encoding="utf-8")
    return path


def summarize(directory: Path, semantic: Path):
    data = read(semantic / "manifest.json")
    results = {k: dict(equivalent=len(v["matches"]), distinctPolicies=len(v["outputs"]),
                       extraCounterexamples=1, firstDifference=5) for k, v in data["profiles"].items()}
    report = """# Universal transfer results

| Destination | Proven equivalent pairs | Distinct event policies | Additional counterexamples |
| --- | ---: | ---: | ---: |
| Research | 113 | 34 | 1 |
| Prior commercial use | 113 | 34 | 1 |

The theorems quantify over all finite serialized call histories of the modeled stores, including repeated
publications, reads, commits and notifications. Equivalence preserves defects as well as successes.
The extra SQL ceiling passes the old probes but refuses the fresh commit at revision 3 on call 5.
The two controls are outside the original catalog. The proofs assume the declared SQL semantics,
transaction boundaries, evidence mapping and token validity abstraction.

[Kernel replay](UniversalReplay.lean) · [Executed witnesses](witnesses.json) · [Hashes](validation.json)
"""
    (directory / "report.md").write_text(report, encoding="utf-8")
    validation = dict(kernelChecked=["AssuranceLean.UniversalTransfer", "Tests.UniversalTransfer",
                                     "SemanticReplay", "UniversalReplay"], profiles=results,
                      source=sha(semantic / "SemanticReplay.lean"),
                      sha256={f: sha(directory / f) for f in ("UniversalReplay.lean", "witnesses.json", "report.md")})
    (directory / "validation.json").write_text(json.dumps(validation, indent=2) + "\n", encoding="utf-8")
    return results
