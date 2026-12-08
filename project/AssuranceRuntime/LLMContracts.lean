import Lean

set_option warningAsError true
namespace AssuranceRuntime.LLMContracts

namespace Citations

structure Key where
  tenant : String
  document : String
  revision : String
  passage : Nat
  deriving DecidableEq, Repr

structure Citation where
  key : Key
  quote : String
  deriving Repr

/-- The host provides the authorized retrieval keys and the versioned passage resolver. -/
structure Context where
  retrieved : List Key
  resolve : Key → Option String

def valid (ctx : Context) (c : Citation) : Bool :=
  ctx.retrieved.contains c.key && ctx.resolve c.key == some c.quote

def SupportedReference (ctx : Context) (c : Citation) : Prop :=
  c.key ∈ ctx.retrieved ∧ ctx.resolve c.key = some c.quote

theorem valid_iff (ctx : Context) (c : Citation) :
    valid ctx c = true ↔ SupportedReference ctx c := by
  simp [valid, SupportedReference]

/-- An empty list supplies no evidence for a report requiring citations. -/
def accept (ctx : Context) (refs : List Citation) : Bool :=
  !refs.isEmpty && refs.all (valid ctx)

theorem accept_iff (ctx : Context) (refs : List Citation) :
    accept ctx refs = true ↔ refs ≠ [] ∧ ∀ c ∈ refs, SupportedReference ctx c := by
  cases refs <;> simp [accept, valid_iff]

end Citations

namespace Spending

/-- One ledger belongs to one budget. The host binds the price and canonical action identity. -/
structure Reservation where
  operation : String
  action : String
  units : Nat
  deriving DecidableEq, Repr

inductive Decision where | book | replay | refuse
  deriving DecidableEq, Repr

def total (ledger : List Reservation) : Nat := (ledger.map Reservation.units).sum

def decideRequest (limit : Nat) (ledger : List Reservation) (r : Reservation) : Decision :=
  match ledger.find? (fun old => old.operation == r.operation) with
  | some old => if old = r then .replay else .refuse
  | none => if r.units + total ledger ≤ limit then .book else .refuse

/-- Only a new booking creates a reservation. Replay and refusal preserve the ledger. -/
def step (limit : Nat) (ledger : List Reservation) (r : Reservation) : List Reservation :=
  if decideRequest limit ledger r = .book then r :: ledger else ledger

theorem book_iff (limit : Nat) (ledger : List Reservation) (r : Reservation) :
    decideRequest limit ledger r = .book ↔
      (∀ old ∈ ledger, old.operation ≠ r.operation) ∧ r.units + total ledger ≤ limit := by
  have missing : ledger.find? (fun old => old.operation == r.operation) = none ↔
      ∀ old ∈ ledger, old.operation ≠ r.operation := by simp
  rw [← missing]
  unfold decideRequest
  split <;> split <;> simp_all

theorem step_within (limit : Nat) (ledger : List Reservation) (r : Reservation)
    (within : total ledger ≤ limit) : total (step limit ledger r) ≤ limit := by
  by_cases h : decideRequest limit ledger r = .book
  · simpa [step, h, total] using (book_iff limit ledger r).mp h |>.2
  · simpa [step, h] using within

theorem history_within (limit : Nat) (requests ledger : List Reservation)
    (within : total ledger ≤ limit) :
    total (requests.foldl (step limit) ledger) ≤ limit := by
  induction requests generalizing ledger with
  | nil => exact within
  | cons r rest ih => exact ih _ (step_within limit ledger r within)

theorem retry_stable (limit : Nat) (ledger : List Reservation) (r : Reservation) :
    step limit (step limit ledger r) r = step limit ledger r := by
  by_cases h : decideRequest limit ledger r = .book
  · have replay : decideRequest limit (r :: ledger) r = .replay := by simp [decideRequest]
    simp [step, h, replay]
  · simp [step, h]

/-- Intervening calls retain the original key, so even a changed payload cannot book it again. -/
theorem booked_key_stays_used (limit : Nat) (requests ledger : List Reservation)
    {old next : Reservation} (present : old ∈ ledger) (same : old.operation = next.operation) :
    decideRequest limit (requests.foldl (step limit) ledger) next ≠ .book := by
  induction requests generalizing ledger with
  | nil =>
    intro booked
    exact ((book_iff limit ledger next).mp booked).1 old present same
  | cons r rest ih =>
    apply ih (step limit ledger r)
    unfold step
    split
    · exact List.mem_cons_of_mem _ present
    · exact present

end Spending

namespace Handoffs

inductive Action where | read | write | delegate
  deriving DecidableEq, Repr

structure Grant where
  holder : String
  tenant : String
  resource : String
  actions : List Action
  start : Nat
  expiry : Nat
  deriving Repr, DecidableEq

def Within (child parent : Grant) : Prop :=
  child.tenant = parent.tenant ∧ child.resource = parent.resource ∧
  (∀ a ∈ child.actions, a ∈ parent.actions) ∧
  parent.start ≤ child.start ∧ child.expiry ≤ parent.expiry

def Active (g : Grant) (now : Nat) : Prop := g.start ≤ now ∧ now < g.expiry

def issue (actor : String) (now : Nat) (parent child : Grant) : Bool :=
  actor == parent.holder && parent.actions.contains .delegate &&
  decide (child.start ≤ now ∧ now < child.expiry) &&
  child.tenant == parent.tenant && child.resource == parent.resource &&
  child.actions.all parent.actions.contains &&
  decide (parent.start ≤ child.start ∧ child.expiry ≤ parent.expiry)

theorem issue_iff (actor : String) (now : Nat) (parent child : Grant) :
    issue actor now parent child = true ↔ actor = parent.holder ∧
      Action.delegate ∈ parent.actions ∧ Active child now ∧ Within child parent := by
  simp [issue, Active, Within, and_assoc]

def Covers (g : Grant) (tenant resource : String) (action : Action) (now : Nat) : Prop :=
  tenant = g.tenant ∧ resource = g.resource ∧ action ∈ g.actions ∧ Active g now

theorem covers_parent {parent child : Grant} (within : Within child parent)
    {tenant resource : String} {a : Action} {t : Nat} (use : Covers child tenant resource a t) :
    Covers parent tenant resource a t := by
  obtain ⟨sameTenant, sameResource, subset, starts, expires⟩ := within
  obtain ⟨ht, hr, member, afterStart, beforeEnd⟩ := use
  exact ⟨ht.trans sameTenant, hr.trans sameResource, subset a member,
    Nat.le_trans starts afterStart, Nat.lt_of_lt_of_le beforeEnd expires⟩

theorem within_trans {child middle root : Grant}
    (first : Within child middle) (second : Within middle root) : Within child root := by
  obtain ⟨t, r, actions, starts, ends⟩ := first
  obtain ⟨t', r', actions', starts', ends'⟩ := second
  exact ⟨t.trans t', r.trans r', fun a h => actions' a (actions a h),
    Nat.le_trans starts' starts, Nat.le_trans ends ends'⟩

end Handoffs
end AssuranceRuntime.LLMContracts
