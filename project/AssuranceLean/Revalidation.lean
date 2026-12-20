import Lean.Data.Json

set_option warningAsError true

namespace Assurance.Revalidation

/-- An evidence pin identifies one assertion about one revision of a scoped subject. -/
structure Pin where
  workspace : String
  profile : String
  subject : String
  predicate : String
  source : String
  revision : Nat
  artifact : String
  deriving DecidableEq, Lean.FromJson, Lean.ToJson

inductive Kind where
  | support | challenge | retire
  deriving DecidableEq, Lean.FromJson, Lean.ToJson

structure Fact where
  pin : Pin
  seq : Nat
  kind : Kind
  start : Nat
  expiry : Nat
  deriving Lean.FromJson, Lean.ToJson

inductive Status where
  | missing | future | expired | superseded | conflicting | supported
  deriving DecidableEq, Lean.ToJson, Repr

/-- The caller supplies authenticated records. The cutoff is knowledge time, not event time. -/
def visible (p : Pin) (cutoff : Nat) (facts : List Fact) :=
  facts.filter fun f => decide (f.pin = p ∧ f.seq ≤ cutoff)

def active (atTime : Nat) (k : Kind) (f : Fact) : Bool :=
  decide (f.kind = k ∧ f.start ≤ atTime ∧ atTime < f.expiry)

def retired (atTime : Nat) (f : Fact) : Bool :=
  decide (f.kind = .retire ∧ f.start ≤ atTime)

def status (p : Pin) (cutoff atTime : Nat) (facts : List Fact) : Status :=
  let known := visible p cutoff facts
  if known.any (active atTime .challenge) then .conflicting
  else if known.any (retired atTime) then .superseded
  else if known.any (active atTime .support) then .supported
  else if known.any (fun f => decide (f.kind = .support ∧ f.expiry ≤ atTime)) then .expired
  else if known.any (fun f => decide (f.kind = .support)) then .future
  else .missing

/-- Alternative pins for a single predicate. An active challenge vetoes the group. -/
def satisfied (states : List Status) : Bool :=
  states.contains .supported && !(states.contains .conflicting)

/-- All required groups must be supported. Empty policies cannot grant permission. -/
def ready (rows : List (List Status)) : Bool :=
  !rows.isEmpty && rows.all satisfied

theorem visible_iff (p : Pin) (cutoff : Nat) (facts : List Fact) (f : Fact) :
    f ∈ visible p cutoff facts ↔ f ∈ facts ∧ f.pin = p ∧ f.seq ≤ cutoff := by
  simp [visible]

theorem supported_iff (p : Pin) (cutoff atTime : Nat) (facts : List Fact) :
    status p cutoff atTime facts = .supported ↔
    (∃ f ∈ visible p cutoff facts, f.kind = .support ∧ f.start ≤ atTime ∧ atTime < f.expiry) ∧
    (¬ ∃ f ∈ visible p cutoff facts, f.kind = .challenge ∧ f.start ≤ atTime ∧ atTime < f.expiry) ∧
    (¬ ∃ f ∈ visible p cutoff facts, f.kind = .retire ∧ f.start ≤ atTime) := by
  simp only [status, List.any_eq_true, active, retired, decide_eq_true_eq]
  repeat' split
  all_goals simp_all
  rename_i _ _ inactive notExpired _
  intro f visibleF isSupport
  exact Nat.lt_of_not_ge fun started =>
    Nat.not_le_of_gt (notExpired f visibleF isSupport) (inactive f visibleF isSupport started)

theorem challenge_precedence (p : Pin) (cutoff atTime : Nat) (facts : List Fact)
    (f : Fact) (known : f ∈ visible p cutoff facts) (kind : f.kind = .challenge)
    (effective : f.start ≤ atTime) (live : atTime < f.expiry) :
    status p cutoff atTime facts = .conflicting := by
  have h : (visible p cutoff facts).any (active atTime .challenge) = true :=
    List.any_eq_true.mpr ⟨f, known, by simp [active, kind, effective, live]⟩
  simp [status, h]

theorem retirement_blocks (p : Pin) (cutoff atTime : Nat) (facts : List Fact)
    (f : Fact) (known : f ∈ visible p cutoff facts) (kind : f.kind = .retire)
    (effective : f.start ≤ atTime) : status p cutoff atTime facts ≠ .supported := by
  intro h
  exact ((supported_iff p cutoff atTime facts).mp h).2.2 ⟨f, known, kind, effective⟩

theorem ready_iff (rows : List (List Status)) :
    ready rows = true ↔ rows ≠ [] ∧ ∀ row ∈ rows,
      Status.supported ∈ row ∧ Status.conflicting ∉ row := by
  simp [ready, satisfied]

theorem later_preserves_history (p : Pin) (cutoff atTime : Nat) (facts : List Fact)
    (f : Fact) (later : cutoff < f.seq) :
    status p cutoff atTime (facts ++ [f]) = status p cutoff atTime facts := by
  have same : visible p cutoff (facts ++ [f]) = visible p cutoff facts := by
    simp [visible, Nat.not_le_of_gt later]
  simp only [status, same]

theorem unrelated_preserves (p : Pin) (cutoff atTime : Nat) (facts : List Fact)
    (f : Fact) (unrelated : f.pin ≠ p) :
    status p cutoff atTime (facts ++ [f]) = status p cutoff atTime facts := by
  have same : visible p cutoff (facts ++ [f]) = visible p cutoff facts := by
    simp [visible, unrelated]
  simp only [status, same]

end Assurance.Revalidation
