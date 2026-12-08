"""Build each contract separately, check the composition proofs and verify the tutorial replay."""
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / "project"))
from test import audit


def main():
    for folder, module in (("issuer", "ReportIssuer"), ("reviewer", "ReportReader"), (".", "ReportComposition")):
        package = HERE / folder
        subprocess.run(["lake", "build", module], cwd=package, check=True)
        subprocess.run(["lake", "env", "leanchecker", module], cwd=package, check=True)

    names = ["AssuranceLib.Composition.compose_ok_iff", "ReportComposition.opened_iff",
             "ReportComposition.opened_within_parent", "ReportComposition.cannot_drop_snapshot",
             "ReportComposition.cannot_widen_authority"]
    source = "import ReportComposition\n" + "\n".join("#print axioms " + name for name in names)
    checked = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=HERE, input=source,
                             capture_output=True, encoding="utf-8", check=True)
    audit(checked.stdout, names)
    print(checked.stdout)

    subprocess.run(["lake", "build", "composition_controls"], cwd=HERE, check=True)
    output = subprocess.check_output(["lake", "exe", "composition_controls"], cwd=HERE)
    cases = json.loads(output)
    fixture = (ROOT / "docs/composition-controls.js").read_text(encoding="utf-8")
    prefix = "// Recorded output of composition_controls.\nconst compositionControls = "
    if not fixture.startswith(prefix) or not fixture.rstrip().endswith(";"):
        raise ValueError("unrecognized tutorial control file")
    if cases != json.loads(fixture[len(prefix):].rstrip()[:-1]):
        raise ValueError("tutorial outcomes differ from the compiled controls")
    print(json.dumps(cases, indent=2))


if __name__ == "__main__":
    main()
