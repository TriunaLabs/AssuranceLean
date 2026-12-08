import AssuranceLean.ProofConstruction
import AssuranceLean.Observation

set_option warningAsError true

namespace Assurance
/-- A revision of a human requirement and its independently stated formal claim. -/
structure Requirement where
  id : String
  revision : String
  description : String
  statement : Prop

structure Workflow (S A : Type) where
  initial : S
  transition : S → A → S
  invariant : S → Prop

namespace Workflow
variable {S A : Type} (w : Workflow S A)
def Initial := w.invariant w.initial
def Preserves := ∀ s a, w.invariant s → w.invariant (w.transition s a)
def Safe := ∀ actions : List A, w.invariant (actions.foldl w.transition w.initial)

theorem derive (initial : w.Initial) (keep : w.Preserves) : w.Safe := by
  have run (xs : List A) (s : S) (h : w.invariant s) : w.invariant (xs.foldl w.transition s) := by
    induction xs generalizing s with
    | nil => exact h
    | cons a xs ih => exact ih _ (keep _ a h)
  exact fun xs => run xs _ initial
end Workflow


structure EffectProgram (I O E : Type) where
  contract : SkillContract I O E
  run : I → O × List E

namespace EffectProgram
variable {I O E : Type} (s : EffectProgram I O E)
def Guarantee := ∀ i, s.contract.ready i → s.contract.ensures i (s.run i).1
def Allowed := ∀ i, s.contract.ready i → ∀ e ∈ (s.run i).2, s.contract.permits i e
def Certified := Implements s.contract s.run
theorem derive (hg : s.Guarantee) (ha : s.Allowed) : s.Certified := ⟨hg, ha⟩
end EffectProgram
end Assurance
