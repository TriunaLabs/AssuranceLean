"""AL-02 replay. Native kernel, independent enumeration and the compiled argument adapter."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
from tempfile import TemporaryDirectory

PROJECT = Path(__file__).resolve().parent
LIB = PROJECT / ".lake/build/lib/lean"
sys.path.insert(0, str(PROJECT / "runtime"))
from countermodels import INPUTS, ROWS, VARIANTS, check_witness, decision, discover

NATIVE = ["AssuranceLean.Countermodel", "AssuranceLean.ReviewLaw", "AssuranceLean.Dependencies",
          "AssuranceLean.Arguments", "ArgumentGate"]
PROFILES = ("research", "prior-use")
# Review baseline. A new target or profile requires an explicit pin diff.
TARGET = "847877059bfd1b4b4feae0aaea9e13d25155dd1adcc51fea36c0f324b0fdba6a"
MAPPINGS = {"research": "458251bcc8c7e863278625b88fe2b4bc1e87dbe26cfba9dda54b7810233149bc",
            "prior-use": "1d3243ce23bd44ffd5c35b1f9185f2401a14f37e7891a4430eb53757b32357cb"}
ROOTS = {"Assurance.Countermodel." + k for k in
         ("refutes_iff", "represented", "search_iff", "exhaustive_iff", "entails_iff", "minimum_iff")}
ROOTS |= {"Assurance.ReviewLaw." + k for k in ("original_exact", "original_safe", "nonvacuous", "corresponds")}
ROOTS.add("Assurance.Arguments.ready_grounded")
PREFIXES = ("Assurance.Countermodel.", "Assurance.ReviewLaw.", "Assurance.Arguments.")
PINNED = ["lean-toolchain", "lakefile.lean", "lake-manifest.json", "Tests/ReviewProofs.lean",
          "validate_countermodels.py",
          *[m.replace(".", "/") + ".lean" for m in NATIVE],
          *["AssuranceLean/" + n + ".lean" for n in ("Knowledge", "Revalidation", "AutomaticRevalidation",
                                                      "Language")],
          *["runtime/" + n + ".py" for n in ("countermodels", "review_correspondence", "test_arguments",
                                              "demo_revalidation", "arguments", "revalidation", "records",
                                              "automatic_revalidation", "documents", "evidence_wire")]]


def require(test, why):
    if not test:
        raise ValueError(why)


def sha(path):
    with path.open("rb") as src:
        return hashlib.file_digest(src, "sha256").hexdigest()


def digest(obj):
    return hashlib.sha256(json.dumps(obj, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def write(path, content):
    with path.open("x", encoding="utf-8", newline="\n") as stream:
        json.dump(content, stream, sort_keys=True, indent=2)
        stream.write("\n")


def capture(command, env=None, timeout=1500):
    try:
        p = subprocess.run(command, cwd=PROJECT, env=env, capture_output=True, text=True,
                           encoding="utf-8", timeout=timeout)
    except (FileNotFoundError, subprocess.TimeoutExpired) as exc:
        raise RuntimeError("PREREQUISITE_UNAVAILABLE or TIMEOUT: " + str(command[0])) from exc
    if p.returncode:
        raise RuntimeError(f"{command[0]} rejected the check\n{(p.stderr + p.stdout)[-2500:]}")
    return p.stdout.strip()


def preflight():
    pin = (PROJECT / "lean-toolchain").read_text().strip()
    prefix = Path(capture(["lake", "env", "lean", "--print-prefix"]))
    exe = ".exe" if os.name == "nt" else ""
    lean = prefix / "bin" / ("lean" + exe)
    checker = prefix / "bin" / ("leanchecker" + exe)
    require(lean.is_file() and checker.is_file(), "PREREQUISITE_UNAVAILABLE: lean or leanchecker")
    version = capture([lean, "--version"])
    require(pin == "leanprover/lean4:v4.35.0" and "version 4.35.0," in version, "TOOLCHAIN_MISMATCH")
    return lean, checker, version


def freeze():
    return {key: sha(PROJECT / key) for key in PINNED}


def closure(graph, roots):
    seen, pending = set(), list(roots)
    while pending:
        node = pending.pop()
        if node not in seen:
            require(node in graph, "missing predecessor " + node)
            seen.add(node)
            pending.extend(graph[node])
    return sorted(seen)


def references(rows, full):
    index = {r["name"]: r for r in rows}
    require(len(index) == len(rows), "duplicate native reference")
    edges = {}
    for n, r in index.items():
        require("type" not in r and "body" not in r, "full term in compact export")
        require(set(r["axioms"]) <= {"propext", "Quot.sound", "Classical.choice"}, "unapproved axiom")
        edges[n] = {x for x in r["typeRefs"] + r["bodyRefs"] if x.startswith(PREFIXES)}
    require({k for k, v in index.items() if v["endpoint"] is not None} == ROOTS, "wrong native target")
    require(set(closure(edges, ROOTS)) == set(index), "unreachable dependency")
    require(len(full) == 1 and full[0]["name"] == "Assurance.ReviewLaw.original_exact", "control root")
    control = full[0]
    for key in ("kind", "typeRefs", "bodyRefs", "axioms"):
        require(control[key] == index[control["name"]][key], "compact and full export disagree")
    for root in ROOTS:
        require(index[root]["kind"] == "theorem", "root must be a theorem")
    users = {k: set() for k in index}
    for key, parents in edges.items():
        for p in parents:
            users[p].add(key)
    impacted = closure(users, ["Assurance.ReviewLaw.required"])
    require("Assurance.ReviewLaw.original_safe" in impacted and
            "Assurance.Arguments.ready_grounded" not in impacted, "unexpected repair scope")
    return dict(nodes=rows, reachable={k: closure(edges, [k]) for k in sorted(ROOTS)},
                targetChange=impacted, controlTypeSHA256=digest(control["type"]),
                controlBodySHA256=digest(control["body"]))


def independent():
    require(len(ROWS) == len(set(ROWS)) == 64 and len(VARIANTS) == 4, "changed denominator")
    results = {k: discover(k) for k in VARIANTS}
    require(results["original"]["status"] == "entailed", "original policy failure")
    for k in VARIANTS[1:]:
        check_witness(k, results[k]["witness"])
        require(discover(k, 1)["status"] == "bounded-no-witness", "truncated scan treated as proof")
    return results


def compare(table, results, profiles, engine):
    require(set(profiles) == set(PROFILES) and set(table) == set(VARIANTS), "missing profile or policy")
    expected = {}
    for k in VARIANTS:
        native = table[k]["cases"]
        require(len(native) == len(ROWS) and table[k]["count"] == results[k]["violations"],
                "native enumeration size or count mismatch")
        lookup = {tuple(v["truth"]): v for v in native}
        require(len(lookup) == len(ROWS), "repeated interpretation")
        for i, row in enumerate(ROWS):
            bits = tuple(x in row for x in INPUTS)
            v = lookup[bits]
            admits, required, routes = decision(row, k)
            require((v["accepts"], v["required"]) == (admits, required), "formula translation mismatch")
            expected[i, k] = dict(row=i, variant=k, truth=list(bits), ready=admits, required=required, routes=routes)
    for profile, data in profiles.items():
        require(data["implementation"] == engine, "stale gate")
        require(digest(data["mapping"]) == data["mappingDigest"] == MAPPINGS[profile], "stale semantic mapping")
        scope = data["mapping"]["scope"]
        require(scope["profile"] == profile and scope["workspace"] == "synthetic", "wrong scope")
        rows = data["observations"]
        actual = {(v["row"], v["variant"]): v for v in rows}
        require(len(actual) == len(rows) and actual == expected, "incomplete or divergent runtime table")


def certificates(results, profiles):
    """Emit only whitelisted constructors and Boolean literals into the frozen query template."""
    lines = ["import AssuranceLean.ReviewLaw", "import AssuranceLean.Language",
             "open Assurance Assurance.Countermodel Assurance.ReviewLaw",
             "set_option warningAsError true", "set_option maxHeartbeats 12000000", "namespace Certificates"]
    for i, profile in enumerate(PROFILES):
        lines.append(f"-- {profile} {profiles[profile]['mappingDigest']}")
        for k in VARIANTS:
            observed = [r for r in profiles[profile]["observations"] if r["variant"] == k]
            observed.sort(key=lambda r: r["truth"])
            bits = ", ".join("true" if r["ready"] else "false" for r in observed)
            label = f"profile{i}_{k}_observed"
            lines += [f"theorem {label} :",
                      f"    (enumerate domain.keys).map (fun v => (candidate .{k}).eval v) =",
                      f"    [{bits}] := by decide",
                      f"run_cmd Lean.Elab.Command.liftTermElabM do Assurance.Language.auditAxioms ``{label}"]
        for k in VARIANTS[1:]:
            witness = results[k]["witness"]
            check_witness(k, witness)
            name = f"profile{i}_{k}"
            lines.append(f"def {name} : Model Input")
            for key in INPUTS:
                lines.append(f"  | .{key} => {str(key in witness).lower()}")
            lines += [f"theorem {name}_checked : checkMinimum domain (challenge .{k}) {name} = true := by decide",
                      f"theorem {name}_minimum : (challenge .{k}).refutes {name} = true ∧",
                      f"    ∀ w, (challenge .{k}).refutes w = true → cost domain {name} ≤ cost domain w :=",
                      f"  (minimum_iff ..).mp {name}_checked",
                      f"#guard !(challenge .original).refutes {name}",
                      f"run_cmd Lean.Elab.Command.liftTermElabM do Assurance.Language.auditAxioms ``{name}_minimum"]
    return "\n".join(lines + ["end Certificates", ""])


def negative_controls(lean, tmp, env, table, results, profiles, engine):
    from copy import deepcopy

    rejected = []
    for case in ("missing", "duplicate", "scope", "mapping", "engine", "changed-result", "weakened-target"):
        data = deepcopy(profiles)
        law = deepcopy(table)
        p = data["research"]
        if case == "missing":
            p["observations"].pop()
        if case == "duplicate":
            p["observations"][-1] = p["observations"][0]
        if case == "scope":
            p["mapping"]["scope"]["profile"] = "prior-use"
            p["mappingDigest"] = digest(p["mapping"])
        if case == "mapping":
            p["mapping"]["purpose"] = "changed"
        if case == "engine":
            p["implementation"] = "0" * 64
        if case == "changed-result":
            p["observations"][0]["ready"] = True
        if case == "weakened-target":
            law["original"]["cases"][0]["required"] = True
        try:
            compare(law, results, data, engine)
        except ValueError:
            rejected.append(case)
        else:
            raise ValueError("missed corruption " + case)
    for case, text, diagnostic in [
        ("axiom", "axiom untrusted : False\ntheorem disguised : False := untrusted\n"
         "run_cmd Lean.Elab.Command.liftTermElabM do Assurance.Language.auditAxioms ``disguised",
         "disallowed axiom"),
        ("placeholder", "theorem incomplete : False := by sorry", "sorry"),
        ("wrong-target", "example : False := Assurance.ReviewLaw.original_safe", "type mismatch")]:
        bad = tmp / "Rejected.lean"
        bad.write_text("import AssuranceLean.ReviewLaw\nimport AssuranceLean.Language\n"
                       "set_option warningAsError true\n" + text + "\n", encoding="utf-8")
        p = subprocess.run([lean, bad], cwd=PROJECT, env=env, capture_output=True,
                           encoding="utf-8", timeout=300)
        require(p.returncode != 0 and diagnostic in (p.stdout + p.stderr).lower(),
                f"expected {case} rejection: {p.stdout[-320:]}")
        rejected.append(case)
    return rejected


def validate(output):
    output.mkdir(exist_ok=False, parents=True)
    pin = freeze()
    require(pin["AssuranceLean/ReviewLaw.lean"] == TARGET, "protected review law changed")
    write(output / "inputs.json", pin)
    lean, checker, version = preflight()
    print("Preflight", version, flush=True)
    capture(["lake", "build", "argument_review", "+AssuranceLean.ReviewLaw",
             "+AssuranceLean.Dependencies", "+AssuranceLean.Language"])
    gate = PROJECT / ".lake/build/bin" / ("argument_review.exe" if os.name == "nt" else "argument_review")
    artifacts = {name: LIB / (name.replace(".", "/") + ".olean") for name in NATIVE}
    artifacts.update(lean=lean, leanchecker=checker, gate=gate)
    before = {k: sha(p) for k, p in artifacts.items()}
    # Distinguish missing dependencies or tactics from a rejected obligation.
    with TemporaryDirectory() as folder:
        probe = Path(folder) / "Probe.lean"
        probe.write_text("import AssuranceLean.ReviewLaw\nimport AssuranceLean.Dependencies\n"
                         "import AssuranceLean.Language\nexample : True := by grind\n"
                         "example : 1 = 1 := by decide\n", encoding="utf-8")
        try:
            capture([lean, probe], dict(os.environ, LEAN_PATH=str(LIB)))
        except RuntimeError as exc:
            raise RuntimeError("PREREQUISITE_UNAVAILABLE: imports or tactics") from exc
    results = independent()
    write(output / "search.json", results)
    print("Independent search", {k: v["violations"] for k, v in results.items()}, flush=True)
    with TemporaryDirectory() as folder:
        tmp = Path(folder)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([folder, str(LIB)]))
        (tmp / "Tests").mkdir()
        proof = tmp / "Tests" / "ReviewProofs.olean"
        inspection = capture([lean, "-o", proof, "Tests/ReviewProofs.lean"], env)
        compact, full, table = (json.loads(line) for line in inspection.splitlines() if line.strip())
        graph = references(compact, full)
        write(output / "references.json", graph)
        write(output / "native.json", table)
        print("Checked native target inventory and", len(compact), "dependency records", flush=True)
        runtime = output / "observations.json"
        print(capture([sys.executable, "-X", "utf8", "-B", "runtime/review_correspondence.py", runtime],
                      timeout=1800), flush=True)
        profiles = json.loads(runtime.read_bytes())
        compare(table, results, profiles, before["gate"])
        src = tmp / "Certificates.lean"
        src.write_text(certificates(results, profiles), encoding="utf-8", newline="\n")
        (output / src.name).write_bytes(src.read_bytes())
        cert = tmp / "Certificates.olean"
        capture([lean, "--root=" + folder, "-o", cert, src], env)
        checked = [*NATIVE, "Tests.ReviewProofs", "Certificates"]
        for module in checked:
            capture([checker, module], env)
            print("Kernel check", module, flush=True)
        rejected = negative_controls(lean, tmp, env, table, results, profiles, before["gate"])
        require(pin == freeze() and before == {k: sha(p) for k, p in artifacts.items()},
                "stale source or changed proof environment")
        require(src.read_bytes() == (output / src.name).read_bytes(), "modified proof")
        receipt = dict(schema="review-correspondence/1", kernel=version, python=platform.python_version(),
                       compiled=before, checked=checked, proof=sha(proof), certificates=sha(cert),
                       rejected=rejected, inputs=INPUTS, variants=VARIANTS,
                       invalidatesOn=["source", "toolchain", "dependency", "mapping", "scope", "gate", "observations"],
                       profiles={k: dict(mapping=v["mappingDigest"], observations=len(v["observations"]))
                                 for k, v in profiles.items()},
                       files={f.name: sha(f) for f in output.iterdir() if f.is_file()})
        write(output / "receipt.json", receipt)
        print("Checked", len(rejected), "negative controls, eight decision tables and six minimum witnesses",
              flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    validate(args.output.resolve())
