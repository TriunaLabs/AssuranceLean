import AssuranceRuntime.RefundRequirement
import AssuranceLean.Dependencies

set_option warningAsError true
open AssuranceRuntime.Refunds AssuranceRuntime.LLMContracts.Spending
open Lean Elab Command

#assurance_dependencies [refund_book_iff, refund_history_within, competing_refund_cannot_book,
  LanguageWalkthrough.RefundLimitV1, LanguageWalkthrough.refundLimitFromHistory]
  within [AssuranceRuntime.Refunds, AssuranceRuntime.LLMContracts.Spending, LanguageWalkthrough]

namespace RefundBehavior

-- Use the actual nullary constructors as the synthesis alphabet.
run_cmd
  let .inductInfo info ← getConstInfo ``Decision | throwError "expected a decision type"
  let labels ← info.ctors.mapM fun name => do
    let ctor ← getConstInfo name
    unless ctor.type == mkConst ``Decision do throwError "expected nullary decisions"
    return name.getString!
  elabCommand (← `(def $(mkIdent `decisions) : List String := $(quote labels)))

structure Probe where
  captured : Nat
  ledger : List Request
  history : List Request
  request : Request
  deriving Lean.FromJson

def before (p : Probe) := p.history.foldl (post p.captured) (p.ledger.map Request.entry)

def outcome (p : Probe) : Decision := decideRefund p.captured (before p) p.request

-- The search sees only state computed by the gate under test, including rejected history steps.
def features (p : Probe) : Json :=
  let ledger := before p
  let req := p.request
  Json.mkObj [("newest", toJson (ledger.head? == some req.entry)),
    ("singleUnit", toJson (req.units == 1)), ("full", toJson (total ledger == p.captured)),
    ("present", toJson (ledger.contains req.entry)), ("zero", toJson (req.units == 0))]

def observe (p : Probe) : Lean.Json :=
  let d := match outcome p with
    | .book => "book"
    | .replay => "replay"
    | .refuse => "refuse"
  Lean.Json.mkObj [("decision", Lean.toJson d), ("before", Lean.toJson (total (before p))),
    ("after", Lean.toJson (total (post p.captured (before p) p.request)))]

end RefundBehavior

def main : IO Unit := do
  let raw ← (← IO.getStdin).getLine
  let probes ← IO.ofExcept <| Lean.fromJson? (α := Array RefundBehavior.Probe) (← IO.ofExcept (Lean.Json.parse raw))
  let req := LanguageWalkthrough.RefundLimitV1
  let revision := Json.mkObj [("id", toJson req.id), ("revision", toJson req.revision)]
  IO.println (Json.mkObj [("requirement", revision), ("decisions", toJson RefundBehavior.decisions),
    ("features", Json.arr (probes.map RefundBehavior.features)),
    ("outcomes", Json.arr (probes.map RefundBehavior.observe))]).compress
