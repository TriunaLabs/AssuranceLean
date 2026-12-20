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

/-- Once booked, a request remains replayable across every finite continuation. -/
theorem acknowledges_later_retry (cap : Nat) (ledger : List Reservation) (req : Request)
    (later : List Request) (book : decideRefund cap ledger req = .book) :
    decideRefund cap (later.foldl (post cap) (post cap ledger req)) req = .replay := by
  have positive := ((refund_book_iff ..).mp book).1
  let sameId := fun old : Reservation => old.operation == req.entry.operation
  have stays (xs : List Request) (l : List Reservation)
      (hit : l.find? sameId = some req.entry) :
      (xs.foldl (post cap) l).find? sameId = some req.entry := by
    induction xs generalizing l with
    | nil => exact hit
    | cons x xs ih =>
      apply ih
      by_cases fresh : decideRefund cap l x = .book
      · have different := ((refund_book_iff ..).mp fresh).2.1 req.entry
          (List.mem_of_find?_eq_some hit)
        have skip : sameId x.entry = false := by
          change (x.id == req.entry.operation) = false
          simp [Ne.symm different]
        simp [post, fresh, skip, hit]
      · simpa [post, fresh] using hit
  have hit := stays later (post cap ledger req) (by simp [post, book, sameId])
  unfold sameId at hit
  simp [decideRefund, positive, decideRequest, hit]

run_cmd
  Lean.Elab.Command.liftTermElabM do
    Assurance.Language.auditAxioms ``acknowledges_later_retry

/-- A supplied row cannot turn a zero-unit request into a replay. -/
theorem refuses_zero_units (cap : Nat) (ledger : List Reservation) (req : Request)
    (zero : req.units = 0) : decideRefund cap ledger req = .refuse := by
  simp [decideRefund, zero]

run_cmd
  Lean.Elab.Command.liftTermElabM do
    Assurance.Language.auditAxioms ``refuses_zero_units

abbrev RefundGate := Nat → List Reservation → Request → Decision

/-- The same commit rule as post, parameterized by the implementation. -/
def commitFor (gate : RefundGate) (cap : Nat) (ledger : List Reservation) (r : Request) :=
  if gate cap ledger r = .book then r.entry :: ledger else ledger

private theorem replay_of_recorded (gate : RefundGate)
    (persistent : ∀ cap l r later, gate cap l r = .book →
      gate cap (List.foldl (commitFor gate cap) (commitFor gate cap l r) later) r = .replay)
    (cap : Nat) (history : List Request) (req : Request)
    (start : List Reservation) (absent : req.entry ∉ start)
    (recorded : req.entry ∈ history.foldl (commitFor gate cap) start) :
    gate cap (history.foldl (commitFor gate cap) start) req = .replay := by
  induction history generalizing start with
  | nil => exact False.elim (absent recorded)
  | cons r later ih =>
    by_cases found : req.entry ∈ commitFor gate cap start r
    · by_cases booked : gate cap start r = .book
      · have eq : req.entry = r.entry := by simpa [commitFor, booked, absent] using found
        have same : req = r := by
          cases req
          cases r
          simpa [Request.entry] using eq
        subst r
        exact persistent cap start req later booked
      · exact False.elim (absent (by simpa [commitFor, booked] using found))
    · exact ih _ found recorded

/-- Agreement on all finite histories, for any gate satisfying even this subset of the six laws. -/
theorem determined_from_empty (other : RefundGate)
    (books : ∀ cap l r, other cap l r = .book ↔
      r.units ≠ 0 ∧ (∀ old ∈ l, old.operation ≠ r.id) ∧ r.units + total l ≤ cap)
    (sound : ∀ cap l r, other cap l r = .replay → r.entry ∈ l)
    (persistent : ∀ cap l r later, other cap l r = .book →
      other cap (List.foldl (commitFor other cap) (commitFor other cap l r) later) r = .replay)
    (cap : Nat) (history : List Request) (req : Request) :
    history.foldl (commitFor other cap) [] = history.foldl (post cap) [] ∧
    other cap (history.foldl (commitFor other cap) []) req =
      decideRefund cap (history.foldl (post cap) []) req := by
  have step : commitFor other cap = post cap := by
    funext l r
    simp [commitFor, post, books, refund_book_iff]
  have back := replay_of_recorded other persistent cap history req [] (by simp)
  rw [step] at back ⊢
  refine ⟨rfl, ?_⟩
  let l := history.foldl (post cap) []
  have replay : other cap l req = .replay ↔ decideRefund cap l req = .replay := by
    constructor
    · intro h
      exact replay_of_recorded decideRefund acknowledges_later_retry cap history req []
        (by simp) (sound cap l req h)
    · intro h
      exact back (replay_requires_booking cap l req h)
  have book := (books cap l req).trans (refund_book_iff cap l req).symm
  change other cap l req = decideRefund cap l req
  generalize other cap l req = x at book replay ⊢
  generalize decideRefund cap l req = y at book replay ⊢
  cases x <;> cases y <;> simp_all

/-- Reverse a well-formed newest-first ledger to reconstruct its booking history.
Together with determined_from_empty this covers supplied ledgers of arbitrary length. -/
theorem valid_ledger_reachable (cap : Nat) (rows : List Request)
    (positive : ∀ r ∈ rows, r.units ≠ 0)
    (uniqueIds : (rows.map Request.id).Nodup)
    (budget : total (rows.map Request.entry) ≤ cap) :
    rows.reverse.foldl (post cap) [] = rows.map Request.entry := by
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    simp only [List.map_cons, List.nodup_cons] at uniqueIds
    have enough : r.units + total (rows.map Request.entry) ≤ cap := by
      simpa [total, Request.entry] using budget
    have fresh : ∀ old ∈ rows.map Request.entry, old.operation ≠ r.id := by
      intro old member
      obtain ⟨other, belongs, rfl⟩ := List.mem_map.mp member
      exact fun eq => uniqueIds.1 (List.mem_map.mpr ⟨other, belongs, eq⟩)
    have book := (refund_book_iff cap (rows.map Request.entry) r).mpr
      ⟨positive r (by simp), fresh, enough⟩
    have tail := ih (fun x h => positive x (List.mem_cons_of_mem _ h)) uniqueIds.2
      (Nat.le_trans (Nat.le_add_left ..) enough)
    simp [List.foldl_append, tail, post, book]

run_cmd
  Lean.Elab.Command.liftTermElabM do
    Assurance.Language.auditAxioms ``determined_from_empty
    Assurance.Language.auditAxioms ``valid_ledger_reachable

end AssuranceRuntime.Refunds
