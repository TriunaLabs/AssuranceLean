import Lean.Data.Json

set_option warningAsError true
namespace AssuranceRuntime.CodeGuard
open Lean

inductive Status where
  | complete | «partial» | unavailable | error | timeout | skipped
  deriving DecidableEq, FromJson

structure Evidence where
  tool : String
  snapshot : String
  status : Status
  qualified : Bool
  deriving FromJson

structure Review where
  expected : String
  candidate : String
  authentic : Bool
  required : List String
  reports : List Evidence
  bound : Bool
  independent : Bool
  dispositions : Bool
  critical : Bool
  counterexample : Bool
  now : Nat
  expiry : Nat
  deriving FromJson

def qualifies (id snapshot : String) (e : Evidence) : Bool :=
  decide (e.tool = id ∧ e.snapshot = snapshot ∧ e.status = .complete ∧ e.qualified = true)

def covered (r : Review) : Bool :=
  !r.required.isEmpty && r.required.all fun id => r.reports.any (qualifies id r.expected)

def eligible (r : Review) : Bool :=
  r.authentic && decide (r.expected = r.candidate) && covered r && r.bound &&
  r.independent && r.dispositions && !r.critical && !r.counterexample && decide (r.now < r.expiry)

theorem exact (r : Review) : eligible r = true ↔
    r.authentic = true ∧ r.expected = r.candidate ∧ covered r = true ∧ r.bound = true ∧
    r.independent = true ∧ r.dispositions = true ∧ r.critical = false ∧
    r.counterexample = false ∧ r.now < r.expiry := by
  simp [eligible, and_assoc]

theorem mandatory {r : Review} (ok : eligible r = true) (id : String) (mem : id ∈ r.required) :
    ∃ e ∈ r.reports, e.tool = id ∧ e.snapshot = r.expected ∧
      e.status = .complete ∧ e.qualified = true := by
  have all := ((exact r).mp ok).2.2.1
  simp [covered, qualifies] at all
  exact all.2 id mem

theorem stale (r : Review) (bad : r.expected ≠ r.candidate ∨ r.expiry ≤ r.now) :
    eligible r = false := by
  rcases bad with h | h
  · simp [eligible, h]
  · simp [eligible, Nat.not_lt.mpr h]

theorem blocked (r : Review) (bad : r.critical = true ∨ r.counterexample = true) :
    eligible r = false := by
  rcases bad with h | h <;> simp [eligible, h]

/-- An advisory editor never issues a decision. A changed document loses inline locations. -/
def inlineVisible (saved buffer : String) (edited : Bool) : Bool :=
  decide (saved = buffer) && !edited

theorem withdraw (saved buffer : String) : inlineVisible saved buffer true = false := by
  simp [inlineVisible]

/-- Synthetic billing effects only. A rejection leaves the operation key unused. -/
structure Attempt where
  authorized : Bool
  sameTenant : Bool
  current : Bool
  observed : Bool
  used : Bool
  deriving FromJson, ToJson, DecidableEq

inductive Variant where
  | guarded | omitAuthorization | omitObservation
  deriving DecidableEq, FromJson

def permitted (a : Attempt) : Bool :=
  a.authorized && a.sameTenant && a.current && a.observed && !a.used

def debit (v : Variant) (a : Attempt) : Bool :=
  (a.authorized || decide (v = .omitAuthorization)) && a.sameTenant && a.current &&
  (a.observed || decide (v = .omitObservation)) && !a.used

def violation (v : Variant) (a : Attempt) : Bool := debit v a && !permitted a

theorem safe (a : Attempt) : debit .guarded a = true ↔
    a.authorized = true ∧ a.sameTenant = true ∧ a.current = true ∧
    a.observed = true ∧ a.used = false := by
  simp [debit, and_assoc]

theorem no_duplicate (v : Variant) (a : Attempt) (h : debit v a = true) :
    debit v {a with used := a.used || debit v a} = false := by
  simp only [h]
  simp [debit]

theorem witness {v : Variant} {xs : List Attempt} {a : Attempt}
    (h : xs.find? (violation v) = some a) :
    a ∈ xs ∧ debit v a = true ∧ permitted a = false := by
  induction xs with
  | nil => simp at h
  | cons b xs ih =>
    by_cases bad : violation v b = true
    · simp [List.find?, bad] at h
      subst b
      simpa [violation] using And.intro (show a ∈ a :: xs from .head _) bad
    · simp [List.find?, bad] at h
      obtain ⟨mem, fails⟩ := ih h
      exact ⟨.tail _ mem, fails⟩

theorem repaired (xs : List Attempt) : xs.find? (violation .guarded) = none := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have ok : violation .guarded a = false := by simp [violation, debit, permitted]
    simp [List.find?, ok, ih]

end AssuranceRuntime.CodeGuard
