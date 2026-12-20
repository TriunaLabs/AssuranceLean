"""Export the two synthetic graphs and their exact, reducible Lean obligations."""
import json

from records import encode, require


def lean_source(report):
    lines = ["import AssuranceLean.Obligations", "import AssuranceLean.MinimumEvidence", "",
             "set_option warningAsError true", "set_option maxHeartbeats 2000000",
             "open Assurance.Revalidation Assurance.Revalidation.Obligations",
             "namespace ObligationReplay", ""]
    refs = {}

    def ref(pin):
        key = encode(pin)
        if key not in refs:
            name = f"p{len(refs)}"
            keys = ["workspace", "profile", "subject", "predicate", "source", "revision", "artifact"]
            lines.append(f"def {name} : Pin := ⟨" + ", ".join(json.dumps(pin[k]) for k in keys) + "⟩")
            refs[key] = name
        return refs[key]

    def array(items):
        return "[" + ", ".join(items) + "]"

    def pins(group):
        return array(map(ref, group))

    def facts(rows):
        return array(f"⟨{ref(f['pin'])}, {f['seq']}, .{f['kind']}, {f['start']}, {f['expiry']}⟩" for f in rows)

    def duty(d):
        path = d["path"]
        return f"⟨⟨{json.dumps(path['route'])}, {pins(path['group'])}⟩, {pins(d['options'])}⟩"

    for name, result in report["profiles"].items():
        tag = name.replace("-", "_")
        first = result["stages"][0]["snapshot"]
        nodes = array(f"⟨{json.dumps(n['name'])}, {array(map(pins, n['groups']))}, {json.dumps(n['parents'])}, "
                      f"{json.dumps(n['mentions'])}⟩" for n in first["graph"])
        catalog = pins(first["catalog"])
        lines += [f"def {tag}Graph : List Node := {nodes}", f"def {tag}Catalog : List Pin := {catalog}", ""]
        for stage in result["stages"]:
            s = stage["snapshot"]
            require(s["graph"] == first["graph"] and s["catalog"] == first["catalog"], "graph changed")
            snap = f"{tag}_{s['atTime']}"
            lines.append(f"def {snap} : Snapshot := ⟨{tag}Graph, {facts(s['facts'])}, "
                         f"{s['cutoff']}, {s['atTime']}, {tag}Catalog⟩")
            for i, (rule, duties) in enumerate(stage["derived"].items()):
                lines.append(f"theorem {snap}_rule{i} : derive {snap} {json.dumps(rule)} = "
                             f"{array(map(duty, duties))} := by decide +kernel")
        for i, receipt in enumerate(result["receipts"]):
            view = receipt["review"]
            rule = view["proposal"]["rule"]
            q = view["witness"]
            require(q["approved"] and not q["pending"], "missing review approval")
            args = f"{q['opened']}, {q['cutoff']}, {q['atTime']}, {facts(q['facts'])}"
            lines += ["", f"-- {rule} under the obligations discovered when both challenges were live",
                      f"def {tag}Review{i} : Resolution.Request :=",
                      f"  ⟨{args}, (paths {tag}Graph {tag}Graph.length {json.dumps(rule)}).map (·.group),",
                      f"   (derive {tag}_13 {json.dumps(rule)}).map (·.options), [], true⟩",
                      f"theorem {tag}_closed{i} : Resolution.close {tag}Review{i} = true := by decide +kernel"]
        plan = result["joint"]
        p = plan["problem"]
        goals = array(f"⟨{json.dumps(g['name'])}, {json.dumps(g['needs'])}, {g['opened']}, "
                      f"(paths {tag}Graph {tag}Graph.length {json.dumps(g['name'])}).map (·.group), "
                      f"(derive {tag}_13 {json.dumps(g['name'])}).map (·.options)⟩" for g in p["goals"])
        lines += ["", f"def {tag}Problem : MinimumEvidence.Problem :=",
                  f"  ⟨{p['cutoff']}, {p['atTime']}, {facts(p['facts'])}, {goals}⟩",
                  f"theorem {tag}_minimum : MinimumEvidence.solve {tag}Problem = "
                  f"{array(map(pins, plan['plans']))} := by decide +kernel", ""]
    return "\n".join(lines + ["end ObligationReplay", ""])
