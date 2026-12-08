import AssuranceRuntime.CaseHistory
open Lean AssuranceRuntime.CaseHistory

inductive Workflow where
  | machineRelease | batchAcceptance
  deriving DecidableEq, FromJson, ToJson

structure Certificate where
  tenant : String
  instrument : String
  start : Nat
  stop : Nat
  deriving FromJson

structure Measurement where
  tenant : String
  subject : String
  workflow : Workflow
  instrument : String
  certificate : String
  measuredAt : Nat
  value : Nat
  deriving FromJson

structure Approval where
  tenant : String
  subject : String
  workflow : Workflow
  policy : String
  measurement : String
  start : Nat
  stop : Nat
  deriving FromJson

structure CaseInput where
  id : String
  tenant : String
  subject : String
  workflow : Workflow
  decidedAt : Nat
  sequence : Nat
  certificateHash : String
  measurementHash : String
  approvalHash : String
  certificate : Certificate
  measurement : Measurement
  approval : Approval
  notices : List Notice
  deriving FromJson

def assess (i : CaseInput) : Json := Id.run do
  let a := i.approval
  let m := i.measurement
  let c := i.certificate
  let r : Receipt := ⟨i.tenant, i.id, i.sequence,
    [[⟨i.approvalHash, i.decidedAt⟩, ⟨i.measurementHash, m.measuredAt⟩, ⟨i.certificateHash, m.measuredAt⟩]]⟩
  let reasons := reasonsAt r i.sequence i.notices
  let valueOK := match i.workflow with
    | .machineRelease => decide (m.value ≤ 4)
    | .batchAcceptance => decide (8 ≤ m.value ∧ m.value ≤ 12)
  let checks : List (String × Bool) := [
    ("scope", decide (a.tenant = i.tenant ∧ m.tenant = i.tenant ∧ c.tenant = i.tenant ∧
      a.subject = i.subject ∧ m.subject = i.subject ∧ a.workflow = i.workflow ∧ m.workflow = i.workflow)),
    ("policy", a.policy == "case-review/1"),
    ("approvalBindsMeasurement", a.measurement == i.measurementHash),
    ("measurementBindsCalibration", decide (m.certificate = i.certificateHash ∧ m.instrument = c.instrument)),
    ("calibratedAtMeasurement", decide (c.start ≤ m.measuredAt ∧ m.measuredAt < c.stop)),
    ("approvedAtDecision", decide (a.start ≤ i.decidedAt ∧ i.decidedAt < a.stop ∧ m.measuredAt ≤ i.decidedAt)),
    ("measurementInRange", valueOK), ("noKnownCorrection", reasons.isEmpty)]
  return Json.mkObj [("accepted", toJson (checks.all Prod.snd)), ("receipt", toJson r),
    ("checks", Json.mkObj (checks.map fun (k,v) => (k,toJson v))), ("reasons", toJson reasons)]

structure Forward where
  correction : Correction
  cutoff : Nat
  receipts : List Receipt
  deriving FromJson

structure AsOf where
  receipt : Receipt
  cutoff : Nat
  notices : List Notice
  deriving FromJson

def main (args : List String) : IO Unit := do
  let raw ← IO.ofExcept <| Json.parse (← (← IO.getStdin).getLine)
  let output ← match args with
    | ["assess"] => pure <| assess (← IO.ofExcept (fromJson? raw))
    | ["impact"] => do
      let i : Forward ← IO.ofExcept (fromJson? raw)
      pure <| toJson ((affected i.correction i.cutoff i.receipts).map fun r =>
        Json.mkObj [("tenant", toJson r.tenant), ("id", toJson r.id), ("paths", toJson (matchingPaths i.correction r))])
    | ["as-of"] => do
      let i : AsOf ← IO.ofExcept (fromJson? raw)
      pure <| toJson (reasonsAt i.receipt i.cutoff i.notices)
    | _ => throw (IO.userError "expected assess, impact or as-of")
  IO.println output.compress
