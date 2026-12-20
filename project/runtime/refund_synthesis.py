"""Enumerate decision functions and materialize independent, proof-carrying refund modules."""
from itertools import product

from records import require


def decision_maps(labels):
    """Every total endofunction on the Lean gate's finite result type, including identity."""
    require(labels and len(set(labels)) == len(labels) and all(s.isidentifier() for s in labels),
            "invalid decision constructors")
    for values in product(labels, repeat=len(labels)):
        yield dict(zip(labels, values))


def definition(name, mapping):
    arms = "\n".join(f"  | .{key} => .{value}" for key, value in mapping.items())
    return f"def {name} : Decision → Decision\n{arms}"


def request_term(request):
    # Used only with the internally generated finite probe alphabet.
    return f'⟨"{request["id"]}", {request["units"]}⟩'


def decision_term(probe):
    cap = probe["captured"]
    history = ", ".join(map(request_term, probe["history"]))
    return (f"decideRefund {cap} ([{history}].foldl (post {cap}) []) "
            f"{request_term(probe['request'])}")


def enumerate_candidates(labels, probes, observations):
    """Use reachable input witnesses for early rejection. Lean checks each proposed rejection."""
    representatives = {}
    for probe, obs in zip(probes, observations, strict=True):
        representatives.setdefault(obs["decision"], probe)
    require(set(representatives) == set(labels), "probes did not reach every decision constructor")
    candidates, rejected = [], []
    checks = ["import AssuranceRuntime.Refunds", "set_option warningAsError true",
              "open AssuranceRuntime.Refunds AssuranceRuntime.LLMContracts.Spending"]
    for i, mapping in enumerate(decision_maps(labels)):
        # The baseline's checked refund_book_iff fixes the truth of booking on each input.
        conflict = next((d for d in labels if (d == "book") != (mapping[d] == "book")), None)
        if conflict is None:
            candidates.append(mapping)
            continue
        probe = representatives[conflict]
        term = decision_term(probe)
        checks.append(definition(f"map{i}", mapping))
        checks.append(f"example : ¬ (map{i} ({term}) = .book ↔ {term} = .book) := by decide")
        rejected.append(dict(mapping=mapping, input=probe, baseline=conflict, candidate=mapping[conflict]))
    return candidates, rejected, "\n".join(checks) + "\n"


def retry_check(mapping):
    """Check the stronger retry property separately, without filtering the search by it."""
    return f"""import AssuranceRuntime.Refunds
import AssuranceLean.Language
set_option warningAsError true
open AssuranceRuntime.Refunds AssuranceRuntime.LLMContracts.Spending

theorem generated_retry_outcome (cap : Nat) (ledger : List Reservation) (req : Request)
    (book : decideRefund cap ledger req = .book) :
    decideRefund cap (post cap ledger req) req = .{mapping['replay']} := by
  have positive := ((refund_book_iff ..).mp book).1
  simp only [post, book, ↓reduceIte]
  have again : Reference.decideRefund cap (req.entry :: ledger) req = .replay := by
    simp [Reference.decideRefund, positive, decideRequest]
  rw [decideRefund, again]
  decide

run_cmd
  Lean.Elab.Command.liftTermElabM do
    Assurance.Language.auditAxioms ``generated_retry_outcome
"""


def materialize(source, mapping):
    """Keep the original gate and its proof as lemmas, then transport booking through the map."""
    # Split only at declaration boundaries. The implementation and its proof are opaque to synthesis.
    declarations = ["def decideRefund ", "def post ", "theorem refund_book_iff ", "theorem refund_step_within "]
    positions = []
    for decl in declarations:
        require(source.count("\n" + decl) == 1, f"expected a single {decl.strip()} declaration")
        positions.append(source.index("\n" + decl) + 1)
    require(positions == sorted(positions), "unexpected refund declaration order")
    gate, post, booking, step = positions
    gate_signature = source[gate:post].split(":=", 1)[0].rstrip()
    theorem_signature = source[booking:step].split(":= by", 1)[0].rstrip()
    return f"""{source[:gate]}namespace Reference

{source[gate:post]}{source[booking:step]}end Reference

{definition("remapDecision", mapping)}

theorem preserves_booking (d : Decision) : remapDecision d = .book ↔ d = .book := by
  cases d <;> decide

{gate_signature} :=
  remapDecision (Reference.decideRefund captured ledger r)

{source[post:booking]}{theorem_signature} := by
  rw [decideRefund, preserves_booking]
  exact Reference.refund_book_iff captured ledger r

{source[step:]}"""
