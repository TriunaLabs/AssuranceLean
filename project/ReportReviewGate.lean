import AssuranceRuntime.ReportReview

open Lean AssuranceRuntime.LLMContracts AssuranceRuntime.ReportReview

deriving instance FromJson, ToJson for Citations.Key
deriving instance FromJson, ToJson for Citations.Citation
deriving instance FromJson, ToJson for Spending.Reservation
deriving instance ToJson for Handoffs.Action
deriving instance ToJson for Handoffs.Grant
deriving instance ToJson for Result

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
  deriving FromJson

def current : Citations.Key := ⟨"team-a", "records-guide", "rev-2", 3⟩
def corpus : Citations.Context :=
  ⟨[current], fun k => if k = current ∨ k = {current with revision := "rev-1"} then
    some "Receipts expire after seven days." else none⟩

def decideEnvelope (e : Envelope) : Json := Id.run do
  let p := e.proposal
  let parent : Handoffs.Grant := ⟨"author", "team-a", "report", [.read, .delegate], 2, 10⟩
  let h : Host := ⟨corpus, 10, e.ledger, "author", 4, parent⟩
  let rights := match p.access with | .read => [.read] | .edit => [.read, .write]
  let child : Handoffs.Grant := ⟨"reviewer", parent.tenant, parent.resource, rights, 4, 8⟩
  let price := match p.size with | .standard => 3 | .extended => 7
  let booking : Spending.Reservation := ⟨e.operation, (toJson p).compress, price⟩
  let result := evaluate h ⟨p.citations, booking, child⟩
  let mut fields := [("decision", toJson result), ("price", toJson price)]
  if result == .dispatch then
    fields := fields ++ [("booking", toJson booking), ("grant", toJson child), ("report", toJson p)]
  return Json.mkObj fields

def main : IO Unit := do
  let line ← (← IO.getStdin).getLine
  let e ← IO.ofExcept (Json.parse line >>= fromJson? (α := Envelope))
  IO.println (decideEnvelope e).compress
