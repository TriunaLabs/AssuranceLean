import AssuranceRuntime.Authority

set_option warningAsError true
namespace AssuranceRuntime.Guarded
open Lean

structure Binding where
  scope : String
  principal : String
  objective : String
  action : String
  resource : String
  recipient : String
  purpose : String
  payload : String
  operation : String
  nonce : String
  deriving DecidableEq, FromJson

structure Stamp where
  incarnation : String
  head : String
  generation : Nat
  revision : Nat
  deriving DecidableEq, FromJson

structure Credits where
  requests : Nat
  bytes : Nat
  deriving DecidableEq, FromJson, ToJson

structure Check where
  requested : Binding
  grant : Binding
  current : Stamp
  snapshot : Stamp
  policy : String
  approvedPolicy : String
  window : Window
  now : Nat
  objectiveAccepted : Bool
  independent : Bool
  covered : Bool
  capable : Bool
  ready : Bool
  fresh : Bool
  running : Bool
  unique : Bool
  available : Credits
  size : Nat
  deriving FromJson

def gates (i : Check) : List (Bool × String) :=
  [(decide (i.requested = i.grant), "SCOPE_MISMATCH"),
   (decide (i.policy = i.approvedPolicy), "POLICY_CHANGED"),
   (decide (i.current = i.snapshot) && i.fresh, "STALE_SNAPSHOT"),
   (i.window.valid i.now, "EXPIRED"),
   (i.objectiveAccepted && i.independent, "REVIEW_REQUIRED"),
   (i.covered && i.capable, "COVERAGE_UNKNOWN"),
   (i.ready, "UNGROUNDED"), (i.running, "STOPPED"), (i.unique, "CONFLICT"),
   (decide (0 < i.available.requests ∧ i.size ≤ i.available.bytes), "BUDGET_EXHAUSTED")]

def refusal : List (Bool × String) → Option String
  | [] => none
  | (pass, why) :: rest => if pass then refusal rest else some why

theorem all_gates (xs : List (Bool × String)) :
    refusal xs = none ↔ ∀ x ∈ xs, x.1 = true := by
  induction xs with
  | nil => simp [refusal]
  | cons x xs ih =>
    rcases x with ⟨b, s⟩
    cases b <;> simp [refusal, ih]

def Authorized (i : Check) : Prop :=
  i.requested = i.grant ∧ i.policy = i.approvedPolicy ∧
  (i.current = i.snapshot ∧ i.fresh = true) ∧
  (i.window.start ≤ i.now ∧ i.now < i.window.expiry) ∧
  (i.objectiveAccepted = true ∧ i.independent = true) ∧
  (i.covered = true ∧ i.capable = true) ∧ i.ready = true ∧ i.running = true ∧
  i.unique = true ∧ (0 < i.available.requests ∧ i.size ≤ i.available.bytes)

theorem exact_admission (i : Check) : refusal (gates i) = none ↔ Authorized i := by
  simp [all_gates, gates, Window.valid, Authorized]

inductive Phase where
  | proposed | reserved | dispatched | observed | absent | superseded
  deriving DecidableEq, FromJson, ToJson

structure Result where
  phase : Phase
  reason : Option String
  debit : Credits
  deliver : Bool
  deriving ToJson

def zero : Credits := ⟨0, 0⟩

/-- The adapter supplies the balance net of *other* reservations. A reservation
    and its debit never count against that balance simultaneously. -/
def step (p : Phase) (i : Check) : Result :=
  match p with
  | .proposed =>
    match refusal (gates i) with
    | none => ⟨.reserved, none, zero, false⟩
    | some why => ⟨.proposed, some why, zero, false⟩
  | .reserved =>
    match refusal (gates i) with
    | none => ⟨.dispatched, none, ⟨1, i.size⟩, true⟩
    | some why => ⟨.superseded, some why, zero, false⟩
  | q => ⟨q, some "CONFLICT", zero, false⟩

theorem dispatch_iff (p : Phase) (i : Check) :
    (step p i).deliver = true ↔ p = .reserved ∧ Authorized i := by
  rw [← exact_admission]
  cases p <;> cases h : refusal (gates i) <;> simp [step, h]

theorem no_charge (p : Phase) (i : Check) (h : (step p i).deliver = false) :
    (step p i).debit = zero := by
  cases p <;> cases e : refusal (gates i) <;> simp [step, e] at *

theorem exact_debit (p : Phase) (i : Check) (h : (step p i).deliver = true) :
    (step p i).debit = ⟨1, i.size⟩ ∧ 1 ≤ i.available.requests ∧ i.size ≤ i.available.bytes := by
  obtain ⟨rfl, ok⟩ := (dispatch_iff p i).mp h
  simp [step, (exact_admission i).mpr ok]
  exact ok.2.2.2.2.2.2.2.2.2

/-- Only correlated independent observations can resolve uncertainty. -/
def reconcile (p : Phase) (matched received : Bool) : Phase :=
  if p = .dispatched ∧ matched then (if received then .observed else .absent) else p

theorem uncertain (p : Phase) (received : Bool) : reconcile p false received = p := by
  simp [reconcile]

theorem no_retry (i : Check) (matched received : Bool) :
    (step (reconcile .dispatched matched received) i).deliver = false := by
  cases matched <;> cases received <;> rfl

/-- For an operation identity, once dispatched no future check can repeat it. -/
theorem at_most_once (i j : Check) (p : Phase) (h : (step p i).deliver = true) :
    (step (step p i).phase j).deliver = false := by
  obtain ⟨rfl, ok⟩ := (dispatch_iff p i).mp h
  simp [step, (exact_admission i).mpr ok]

def deliveries : Phase → List Check → Nat
  | _, [] => 0
  | p, i :: rest =>
    let r := step p i
    (if r.deliver then 1 else 0) + deliveries r.phase rest

theorem terminal (p : Phase) (xs : List Check) (h : p ≠ .reserved) (k : p ≠ .proposed) :
    deliveries p xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases p <;> simp_all [deliveries, step]

theorem history_once (p : Phase) (xs : List Check) : deliveries p xs ≤ 1 := by
  induction xs generalizing p with
  | nil => simp [deliveries]
  | cons x xs ih =>
    simp only [deliveries]
    cases h : (step p x).deliver with
    | false => simpa using ih (step p x).phase
    | true =>
      obtain ⟨rfl, ok⟩ := (dispatch_iff p x).mp h
      simp [step, (exact_admission x).mpr ok, terminal .dispatched xs (by decide) (by decide)]

structure Limits where
  permits : String → Prop
  lineage : String → Prop
  untilTick : Nat

def restrict (a b : Limits) : Limits :=
  ⟨fun x => a.permits x ∧ b.permits x, fun x => a.lineage x ∨ b.lineage x,
   min a.untilTick b.untilTick⟩

def Narrower (b a : Limits) : Prop :=
  (∀ x, b.permits x → a.permits x) ∧ (∀ x, a.lineage x → b.lineage x) ∧ b.untilTick ≤ a.untilTick

theorem child (a b : Limits) : Narrower (restrict a b) a ∧ Narrower (restrict a b) b :=
  ⟨⟨fun _ h => h.1, fun _ h => Or.inl h, Nat.min_le_left ..⟩,
   ⟨fun _ h => h.2, fun _ h => Or.inr h, Nat.min_le_right ..⟩⟩

theorem transitive {a b c : Limits} (h : Narrower b a) (k : Narrower c b) : Narrower c a :=
  ⟨fun x z => h.1 x (k.1 x z), fun x z => k.2.1 x (h.2.1 x z), Nat.le_trans k.2.2 h.2.2⟩

end AssuranceRuntime.Guarded
