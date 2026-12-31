import Lean.Data.Json
set_option warningAsError true
namespace Assurance.Curriculum
open Lean

def survivors {H E : Type} (predict : H → E → Bool) (models : List H) (evidence : List E) :=
  models.filter fun h => evidence.all (predict h)

theorem resume {H E : Type} (p : H → E → Bool) (hs : List H) (a b : List E) :
    survivors p (survivors p hs a) b = survivors p hs (a ++ b) := by
  simp [survivors, List.filter_filter, List.all_append, Bool.and_comm]

theorem exact_survivor {H E : Type} (p : H → E → Bool) (hs : List H) (es : List E) (h : H) :
    h ∈ survivors p hs es ↔ h ∈ hs ∧ ∀ e ∈ es, p h e = true := by
  simp [survivors]

def unanimous (answers : List Bool) := !answers.isEmpty && answers.all id

theorem agreement (xs : List Bool) : unanimous xs = true ↔ xs ≠ [] ∧ ∀ x ∈ xs, x = true := by
  simp [unanimous]

abbrev Model := List Bool
structure Catalog where
  models : List Model
  questions : List Nat
  target : Model
  deriving FromJson

def vector (m : Model) (qs : List Nat) := qs.map fun i => m[i]?

def separates (c : Catalog) (qs : List Nat) : Bool :=
  c.models.all fun a => c.models.all fun b => decide (vector a qs = vector b qs → a = b)

def teaches (c : Catalog) (qs : List Nat) : Bool :=
  c.models.contains c.target && c.models.all fun m =>
    decide (vector m qs = vector c.target qs → m = c.target)

def subsets : List Nat → List (List Nat)
  | [] => [[]]
  | q :: qs => let s := subsets qs; s ++ s.map (q :: ·)

theorem enumerates (xs ys : List Nat) : xs ∈ subsets ys ↔ xs.Sublist ys := by
  induction ys generalizing xs with
  | nil => simp [subsets]
  | cons y ys ih =>
    simp only [subsets, List.mem_append, List.mem_map]
    rw [ih xs]
    constructor
    · rintro (h|⟨s,h,rfl⟩)
      · exact h.cons _
      · exact (ih s).mp h |>.cons_cons _
    · intro h
      cases h with
      | cons _ h => exact .inl h
      | cons_cons _ h => exact .inr ⟨_, (ih _).mpr h, rfl⟩

def minima (works : List Nat → Bool) (qs : List Nat) : List (List Nat) :=
  let valid := (subsets qs).filter works
  valid.filter fun xs => valid.all fun ys => decide (xs.length ≤ ys.length)

theorem minimum_iff (p : List Nat → Bool) (qs xs : List Nat) :
    xs ∈ minima p qs ↔ (xs.Sublist qs ∧ p xs = true) ∧
      ∀ ys, ys.Sublist qs → p ys = true → xs.length ≤ ys.length := by
  simp [minima, enumerates]
  grind

def decode (c : Catalog) (qs : List Nat) :=
  c.models.filter fun m => vector m qs == vector c.target qs

theorem unique {c : Catalog} {qs : List Nat} (h : separates c qs = true)
    {a b : Model} (x : a ∈ decode c qs) (y : b ∈ decode c qs) : a = b := by
  simp [separates] at h
  simp [decode] at x y
  exact (h a x.1 b y.1).resolve_left (fun bad => bad (x.2.trans y.2.symm))

structure Argument where
  premises : List Bool
  conclusion : Bool
  deriving FromJson

def counterexample (a : Argument) := a.premises.all id && !a.conclusion

theorem invalid (a : Argument) : counterexample a = true ↔
    (∀ x ∈ a.premises, x = true) ∧ a.conclusion = false := by simp [counterexample]

end Assurance.Curriculum
