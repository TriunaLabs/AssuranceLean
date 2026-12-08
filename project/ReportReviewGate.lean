import AssuranceRuntime.ReportReview

open Lean AssuranceRuntime.LLMContracts AssuranceRuntime.ReportReview

deriving instance FromJson, ToJson for Citations.Key
deriving instance FromJson, ToJson for Citations.Citation
deriving instance FromJson, ToJson for Spending.Reservation
deriving instance FromJson, ToJson for Handoffs.Action
deriving instance FromJson, ToJson for Handoffs.Grant
deriving instance ToJson for Result
deriving instance ToJson for OpenDecision

inductive ReviewSize where | standard | extended
  deriving FromJson, ToJson
inductive Access where | read | edit
  deriving FromJson, ToJson

structure Proposal where
  summary : String
  citations : List Citations.Citation
  size : ReviewSize
  access : Access
  deriving FromJson, ToJson

structure Envelope where
  operation : String
  ledger : List Spending.Reservation
  proposal : Proposal
  now : Nat
  deriving FromJson

structure OpenInput where
  grant : Handoffs.Grant
  actor : String
  tenant : String
  resource : String
  now : Nat
  revoked : Bool
  deriving FromJson

def current : Citations.Key := ⟨"team-a", "records-guide", "rev-2", 3⟩
def corpus : Citations.Context :=
  ⟨[current], fun k => if k = current ∨ k = {current with revision := "rev-1"} then
    some "Receipts expire after seven days." else none⟩

def decideEnvelope (e : Envelope) : Json := Id.run do
  let p := e.proposal
  let parent : Handoffs.Grant := ⟨"author", "team-a", "report", [.read, .delegate], 2, 10⟩
  let h : Host := ⟨corpus, 10, e.ledger, "author", e.now, parent⟩
  let rights := match p.access with | .read => [.read] | .edit => [.read, .write]
  let child : Handoffs.Grant := ⟨"reviewer", parent.tenant, parent.resource, rights, 4, 8⟩
  let price := match p.size with | .standard => 3 | .extended => 7
  let booking : Spending.Reservation := ⟨e.operation, (toJson p).compress, price⟩
  let result := evaluate h ⟨p.citations, booking, child⟩
  let mut fields := [("decision", toJson result), ("price", toJson price)]
  if result == .dispatch then
    fields := fields ++ [("booking", toJson booking), ("grant", toJson child), ("report", toJson p)]
  return Json.mkObj fields

def main (args : List String) : IO Unit := do
  let line ← (← IO.getStdin).getLine
  let json ← IO.ofExcept (Json.parse line)
  match args with
  | ["open"] =>
    let e ← IO.ofExcept (fromJson? (α := OpenInput) json)
    IO.println (toJson (decideOpen e.grant e.actor e.tenant e.resource e.now e.revoked)).compress
  | [] =>
    let e ← IO.ofExcept (fromJson? (α := Envelope) json)
    IO.println (decideEnvelope e).compress
  | _ => throw (IO.userError "expected no arguments or open")
