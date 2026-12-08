import AssuranceLean.Core
import Lean
set_option warningAsError true

/-- Searchable operational rules. A proof author can also register local rules. -/
register_label_attr assurance_rule

namespace Assurance
/-- A skill records both its result and its requested effect list. -/
structure SkillContract (I O E : Type) where
  ready : I → Prop
  ensures : I → O → Prop
  permits : I → E → Prop

structure Implements (c : SkillContract I O E) (run : I → O × List E) : Prop where
  guarantee : ∀ i, c.ready i → c.ensures i (run i).1
  effects : ∀ i, c.ready i → ∀ e ∈ (run i).2, c.permits i e
end Assurance

/-- Expose contract guarantees, per-effect obligations, implications and logical products. -/
macro "assurance_decompose" : tactic =>
  `(tactic| repeat' first | (intro) | apply Assurance.Implements.mk | apply And.intro | apply Iff.intro)

/-- Bounded, backtracking search over local hypotheses and registered lemmas. -/
macro "assurance_search" : tactic =>
  `(tactic| solve_by_elim (maxDepth := 8) (exfalso := false) (constructor := false) only [*] using $(Lean.mkIdent `assurance_rule))

macro "assurance_prove" : tactic =>
  `(tactic|
    (repeat' first | assumption | assurance_search | (intro) |
       apply Assurance.Implements.mk | apply And.intro | apply Iff.intro
     all_goals first | rfl | decide | omega))
