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

inductive OpenDecision where
  | opened | revoked | wrongHolder | wrongScope | missingRead | tooEarly | expired
  deriving DecidableEq, Repr

/-- The host loads the grant attached to this delivery and its current revocation record. -/
def decideOpen (grant : Handoffs.Grant) (actor tenant resource : String)
    (now : Nat) (revoked : Bool) : OpenDecision :=
  if revoked then .revoked
  else if actor ≠ grant.holder then .wrongHolder
  else if tenant ≠ grant.tenant ∨ resource ≠ grant.resource then .wrongScope
  else if Handoffs.Action.read ∉ grant.actions then .missingRead
  else if now < grant.start then .tooEarly
  else if grant.expiry ≤ now then .expired
  else .opened

theorem opened_iff (g : Handoffs.Grant) (actor tenant resource : String)
    (now : Nat) (revoked : Bool) :
    decideOpen g actor tenant resource now revoked = .opened ↔
      revoked = false ∧ actor = g.holder ∧ Handoffs.Covers g tenant resource .read now := by
  cases revoked <;> simp [decideOpen, Handoffs.Covers, Handoffs.Active] <;> grind

theorem revoked_denies (g : Handoffs.Grant) (actor tenant resource : String) (now : Nat) :
    decideOpen g actor tenant resource now true = .revoked := rfl

theorem expired_never_opens (g : Handoffs.Grant) (actor tenant resource : String)
    (now : Nat) (revoked : Bool) (expired : g.expiry ≤ now) :
    decideOpen g actor tenant resource now revoked ≠ .opened := by
  intro opened
  obtain ⟨_, _, _, _, _, _, beforeExpiry⟩ := (opened_iff g actor tenant resource now revoked).mp opened
  exact Nat.not_lt_of_ge expired beforeExpiry

end AssuranceRuntime.ReportReview
