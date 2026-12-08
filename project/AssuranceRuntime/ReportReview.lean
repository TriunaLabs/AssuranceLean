import AssuranceRuntime.LLMContracts

set_option warningAsError true
namespace AssuranceRuntime.ReportReview
open LLMContracts

inductive Result where
  | staleOrInvalidCitation | budgetRefused | handoffRefused | replay | dispatch
  deriving DecidableEq, Repr

structure Request where
  refs : List Citations.Citation
  booking : Spending.Reservation
  child : Handoffs.Grant

structure Host where
  sources : Citations.Context
  limit : Nat
  ledger : List Spending.Reservation
  actor : String
  now : Nat
  parent : Handoffs.Grant

/-- All three checks precede the single booking and reviewer delivery. -/
def evaluate (h : Host) (r : Request) : Result :=
  if !Citations.accept h.sources r.refs then .staleOrInvalidCitation
  else
    let budget := Spending.decideRequest h.limit h.ledger r.booking
    if budget == .refuse then .budgetRefused
    else if !Handoffs.issue h.actor h.now h.parent r.child then .handoffRefused
    else if budget == .replay then .replay else .dispatch

/-- Characterize a fresh dispatch in terms of the three independent contracts. -/
theorem dispatch_iff (h : Host) (r : Request) :
    evaluate h r = .dispatch ↔
      (r.refs ≠ [] ∧ ∀ c ∈ r.refs, Citations.SupportedReference h.sources c) ∧
      ((∀ old ∈ h.ledger, old.operation ≠ r.booking.operation) ∧
        r.booking.units + Spending.total h.ledger ≤ h.limit) ∧
      (h.actor = h.parent.holder ∧ Handoffs.Action.delegate ∈ h.parent.actions ∧
        Handoffs.Active r.child h.now ∧ Handoffs.Within r.child h.parent) := by
  rw [← Citations.accept_iff, ← Spending.book_iff, ← Handoffs.issue_iff]
  cases hc : Citations.accept h.sources r.refs <;>
    cases hb : Spending.decideRequest h.limit h.ledger r.booking <;>
    cases hg : Handoffs.issue h.actor h.now h.parent r.child <;>
    simp [evaluate, hc, hb, hg]

end AssuranceRuntime.ReportReview
