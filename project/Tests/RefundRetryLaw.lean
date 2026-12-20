import AssuranceRuntime.Refunds
import AssuranceLean.Language

set_option warningAsError true
open AssuranceRuntime.Refunds AssuranceRuntime.LLMContracts.Spending

/-- The missing fourth obligation, checked against the original refund gate. -/
theorem acknowledges_booked_retry (cap : Nat) (ledger : List Reservation) (req : Request)
    (book : decideRefund cap ledger req = .book) :
    decideRefund cap (post cap ledger req) req = .replay := by
  have positive := ((refund_book_iff ..).mp book).1
  simp only [post, book, ↓reduceIte]
  simp [decideRefund, positive, decideRequest]

run_cmd
  Lean.Elab.Command.liftTermElabM do
    Assurance.Language.auditAxioms ``acknowledges_booked_retry
