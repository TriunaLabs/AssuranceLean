"""Enumerate decision functions and materialize independent, proof-carrying refund modules."""
from itertools import combinations, permutations, product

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
    initial = ", ".join(f"Request.entry {request_term(r)}" for r in probe["ledger"])
    return (f"decideRefund {cap} ([{history}].foldl (post {cap}) [{initial}]) "
            f"{request_term(probe['request'])}")


# Boolean expressions evaluated by RefundBehavior.features on each ledger.
ATOMS = {"newest": "ledger.head? == some r.entry", "singleUnit": "r.units == 1",
         "full": "total ledger == captured"}
EXTENDED_ATOMS = {"present": "ledger.contains r.entry", **ATOMS, "zero": "r.units == 0"}


def guard_term(guard):
    return " && ".join(("" if value else "!") + f"({EXTENDED_ATOMS[key]})"
                       for key, value in guard.items()) or "true"


def conditional_candidates(labels, probes, observations, features, *, law_count=5):
    """Search every directed single-result change under zero, one or two signed tests."""
    require(len(probes) == len(observations) == len(features), "incomplete condition inputs")
    rejected, survivors, equivalent = [], [], []
    seen = {}
    for size in range(3):
        for keys in combinations(EXTENDED_ATOMS if law_count >= 7 else ATOMS, size):
            for values in product([True, False], repeat=size):
                guard = dict(zip(keys, values))
                active = [i for i, row in enumerate(features)
                          if all(row[k] == value for k, value in guard.items())]
                for old, new in permutations(labels, 2):
                    mapping = {d: new if d == old else d for d in labels}
                    spec = dict(guard=guard, mapping=mapping)
                    changes = tuple(i for i in active if observations[i]["decision"] == old)
                    # These are finite screening tests. Only universal Lean proofs admit a gate.
                    for i in changes:
                        if "book" in (old, new):
                            reason = "refund_book_iff"
                        elif law_count >= 7 and features[i]["zero"] and new != "refuse":
                            reason = "refuses_zero_units"
                        elif new == "replay" and not features[i]["present"]:
                            reason = "replay_requires_booking"
                        elif old == "replay" and features[i]["newest"]:
                            # A reachable ledger with this exact head is the post-state of its booking.
                            reason = "acknowledges_booked_retry"
                        elif law_count >= 6 and old == "replay" and not probes[i]["ledger"]:
                            reason = "acknowledges_later_retry"
                        else:
                            continue
                        rejected.append(dict(**spec, obligation=reason, input=probes[i]))
                        break
                    else:
                        signature = (changes, new)
                        if not changes or signature in seen:
                            equivalent.append(dict(**spec, sameOnProbesAs=seen.get(signature, "baseline")))
                        else:
                            name = f"conditional-{len(survivors) + 1}"
                            seen[signature] = name
                            survivors.append(dict(**spec, name=name, changes=changes))
    return survivors, rejected, equivalent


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


def materialize(source, mapping, guard=None, laws=None, *, law_count=5):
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
    original = "Reference.decideRefund captured ledger r"
    body = f"remapDecision ({original})"
    booking_proof = """rw [decideRefund, preserves_booking]
  exact Reference.refund_book_iff captured ledger r"""
    origin, extra = "", ""
    if guard is not None:
        # Reuse the original replay proof inside Reference. The new gate must establish
        # the selected laws in its own namespace, with the same statements as the baseline.
        start = laws.index("theorem replay_requires_booking ")
        origin = laws[start:laws.index("run_cmd", start)]
        body = f"if {guard_term(guard)} then {body} else {original}"
        booking_proof = """unfold decideRefund
  split <;> simp only [preserves_booking, Reference.refund_book_iff]"""
        if law_count >= 6:
            start = laws.index("theorem acknowledges_later_retry ")
            persistence = laws[start:laws.index("run_cmd", start)]
            # The guard must imply membership whenever it can introduce a replay.
            membership = "cases ledger <;> simp_all"
            if guard.get("present"):
                membership = "rename_i active\n    simp at active\n    exact active.1"
            extra = f"""
section
attribute [local simp] Reference.decideRefund remapDecision
{persistence}end

theorem acknowledges_booked_retry (cap : Nat) (ledger : List Reservation) (req : Request)
    (book : decideRefund cap ledger req = .book) :
    decideRefund cap (post cap ledger req) req = .replay :=
  acknowledges_later_retry cap ledger req [] book

theorem replay_requires_booking (cap : Nat) (ledger : List Reservation) (req : Request)
    (replay : decideRefund cap ledger req = .replay) : req.entry ∈ ledger := by
  unfold decideRefund at replay
  split at replay
  · {membership}
  · exact Reference.replay_requires_booking cap ledger req replay
"""
            if law_count >= 7:
                extra += """
theorem refuses_zero_units (cap : Nat) (ledger : List Reservation) (req : Request)
    (zero : req.units = 0) : decideRefund cap ledger req = .refuse := by
  simp [decideRefund, Reference.decideRefund, zero]
"""
        else:
            extra = """
theorem acknowledges_booked_retry (cap : Nat) (ledger : List Reservation) (req : Request)
    (book : decideRefund cap ledger req = .book) :
    decideRefund cap (post cap ledger req) req = .replay := by
  have positive := ((refund_book_iff ..).mp book).1
  simp only [post, book, ↓reduceIte]
  simp [decideRefund, Reference.decideRefund, positive, decideRequest]

theorem replay_requires_booking (cap : Nat) (ledger : List Reservation) (req : Request)
    (replay : decideRefund cap ledger req = .replay) : req.entry ∈ ledger := by
  have reflects : ∀ d, remapDecision d = .replay → d = .replay := by
    intro d
    cases d <;> decide
  apply Reference.replay_requires_booking cap ledger req
  unfold decideRefund at replay
  split at replay
  · exact reflects _ replay
  · exact replay
"""
    return f"""{source[:gate]}namespace Reference

{source[gate:post]}{source[booking:step]}{origin}end Reference

{definition("remapDecision", mapping)}

theorem preserves_booking (d : Decision) : remapDecision d = .book ↔ d = .book := by
  cases d <;> decide

{gate_signature} :=
  {body}

{source[post:booking]}{theorem_signature} := by
  {booking_proof}
{extra}
{source[step:]}"""
