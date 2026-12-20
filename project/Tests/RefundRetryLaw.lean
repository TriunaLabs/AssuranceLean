import AssuranceRuntime.Refunds
import AssuranceLean.Language

set_option warningAsError true
namespace AssuranceRuntime.Refunds
open AssuranceRuntime.LLMContracts.Spending

/-- An immediate retry of a successful booking must be acknowledged. -/
theorem acknowledges_booked_retry (cap : Nat) (ledger : List Reservation) (req : Request)
    (book : decideRefund cap ledger req = .book) :
    decideRefund cap (post cap ledger req) req = .replay := by
  have positive := ((refund_book_iff ..).mp book).1
  simp only [post, book, ↓reduceIte]
  simp [decideRefund, positive, decideRequest]

/-- A replay must refer to the exact refund already in this capture's ledger. -/
theorem replay_requires_booking (cap : Nat) (ledger : List Reservation) (req : Request)
    (replay : decideRefund cap ledger req = .replay) : req.entry ∈ ledger := by
  unfold decideRefund at replay
  split at replay
  · contradiction
  unfold decideRequest at replay
  split at replay
  · split at replay
    · subst_vars
      exact List.mem_of_find?_eq_some (by assumption)
    · contradiction
  · split at replay <;> contradiction

run_cmd
  Lean.Elab.Command.liftTermElabM do
    Assurance.Language.auditAxioms ``acknowledges_booked_retry
    Assurance.Language.auditAxioms ``replay_requires_booking

end AssuranceRuntime.Refunds
