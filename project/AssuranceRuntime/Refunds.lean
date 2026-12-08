import AssuranceRuntime.LLMContracts

set_option warningAsError true
namespace AssuranceRuntime.Refunds
open LLMContracts.Spending

/-- A request ID is scoped to one immutable capture, in integer minor units. -/
structure Request where
  id : String
  units : Nat
  deriving Lean.FromJson

def Request.entry (r : Request) : Reservation := ⟨r.id, "refund", r.units⟩

def decideRefund (captured : Nat) (ledger : List Reservation) (r : Request) : Decision :=
  if r.units = 0 then .refuse else decideRequest captured ledger r.entry

def post (captured : Nat) (ledger : List Reservation) (r : Request) : List Reservation :=
  if decideRefund captured ledger r = .book then r.entry :: ledger else ledger

theorem refund_book_iff (captured : Nat) (ledger : List Reservation) (r : Request) :
    decideRefund captured ledger r = .book ↔
      r.units ≠ 0 ∧ (∀ old ∈ ledger, old.operation ≠ r.id) ∧
        r.units + total ledger ≤ captured := by
  by_cases zero : r.units = 0
  · simp [decideRefund, zero]
  · simpa [decideRefund, zero, Request.entry] using book_iff captured ledger r.entry

theorem refund_step_within (captured : Nat) (ledger : List Reservation) (r : Request)
    (within : total ledger ≤ captured) : total (post captured ledger r) ≤ captured := by
  by_cases book : decideRefund captured ledger r = .book
  · simpa [post, book, total, Request.entry] using ((refund_book_iff ..).mp book).2.2
  · simpa [post, book] using within

/-- This covers every finite serialization of committed decisions for this capture. -/
theorem refund_history_within (captured : Nat) (requests : List Request) (ledger : List Reservation)
    (within : total ledger ≤ captured) :
    total (requests.foldl (post captured) ledger) ≤ captured := by
  induction requests generalizing ledger with
  | nil => exact within
  | cons r rest ih => exact ih _ (refund_step_within captured ledger r within)

theorem refund_cap_from_capture (captured : Nat) (requests : List Request) :
    total (requests.foldl (post captured) []) ≤ captured :=
  refund_history_within captured requests [] (Nat.zero_le captured)

/-- Either request can be first. Once booked, its units count against its competitor. -/
theorem competing_refund_cannot_book (captured : Nat) (ledger : List Reservation) (first next : Request)
    (book : decideRefund captured ledger first = .book)
    (over : captured < total ledger + first.units + next.units) :
    decideRefund captured (post captured ledger first) next ≠ .book := by
  intro second
  have enough := ((refund_book_iff ..).mp second).2.2
  simp [post, book, total, Request.entry] at enough
  unfold total at over
  omega

end AssuranceRuntime.Refunds
