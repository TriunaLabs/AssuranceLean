"""Reference-only impact planning for a trusted AL-02 replay artifact."""
from dataclasses import asdict, dataclass
import json
from pathlib import Path

from records import digest, encode, require

CHANGE = "proof-change"
LAW = "Assurance.ReviewLaw."
CM = "Assurance.Countermodel."
PROJECT = Path(__file__).resolve().parents[1]


@dataclass(frozen=True)
class ProofIndex:
    receipt: str
    policy: str
    target: str
    scope: str
    roots: tuple
    nodes: frozenset
    edges: tuple
    inputs: tuple
    gate: str

    @classmethod
    def read(cls, folder, profile):
        data = (folder / "receipt.json").read_bytes()
        receipt = json.loads(data)
        require(receipt["schema"] == "review-correspondence/1", "unknown proof receipt")

        def load(name):
            content = (folder / name).read_bytes()
            require(digest(content) == receipt["files"][name], "altered proof artifact")
            return json.loads(content)

        mapping = load("observations.json")[profile]["mapping"]
        require(digest(encode(mapping)) == receipt["profiles"][profile]["mapping"]
                and mapping["scope"]["profile"] == profile, "wrong proof mapping")
        graph = load("references.json")
        nodes = frozenset(r["name"] for r in graph["nodes"])
        roots = tuple(sorted(graph["reachable"]))
        require(set(roots) <= nodes and LAW + "original_safe" in roots, "missing proof root")
        edges = tuple(sorted({(p, r["name"]) for r in graph["nodes"]
                              for p in r["typeRefs"] + r["bodyRefs"] if p in nodes}))
        inputs = load("inputs.json")
        require({"lean-toolchain", "AssuranceLean/ReviewLaw.lean", "ArgumentGate.lean",
                 "runtime/arguments.py"} <= inputs.keys(), "incomplete proof inputs")
        for name in inputs:
            require((PROJECT / name).resolve().is_relative_to(PROJECT), "invalid input path")
        return cls(digest(data), mapping["policy"], mapping["target"], digest(encode(mapping["scope"])),
                   roots, nodes, edges, tuple(sorted(inputs.items())), receipt["compiled"]["gate"])

    def drift(self, root=PROJECT):
        """Conservative hold for byte changes without a reviewed declaration-level mapping."""
        changed = []
        for name, expected in self.inputs:
            path = root / name
            if (not path.resolve().is_relative_to(root) or not path.is_file()
                    or digest(path.read_bytes()) != expected):
                changed.append(name)
        return changed

    def check(self, policy):
        require(self.policy == policy.sha256 and self.target in policy.rules
                and self.scope == digest(encode(asdict(policy.scope))), "wrong receipt scope or policy")
        require(self.gate == digest(policy.gate.read_bytes()) and not self.drift(), "stale proof inputs")

    def plan(self, names):
        changed = set(names)
        missing = changed - self.nodes
        if missing:
            changed.update(self.nodes)
        while True:
            before = len(changed)
            changed.update(child for parent, child in self.edges if parent in changed)
            if len(changed) == before:
                break
        roots = set(self.roots)
        counter = bool(changed & {LAW + "challenge", CM + "minimum_iff", CM + "checkMinimum",
                                   CM + "search", LAW + "required", LAW + "candidate", LAW + "domain"})
        correspondence = bool(changed & {LAW + "corresponds", LAW + "required", LAW + "candidate",
                                          LAW + "domain", LAW + "challenge"})
        return dict(receipt=self.receipt, changed=sorted(set(names)), unknown=sorted(missing),
                    proofs=sorted(roots & changed), preserved=sorted(roots - changed),
                    counterexamples=counter, correspondence=correspondence)
