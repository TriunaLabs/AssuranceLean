import AssuranceLean.RepairSelection

set_option warningAsError true
namespace Assurance.RequirementEvolution
open UniversalRepair RepairSelection

variable {E : Type} [DecidableEq E]

/-- The old certificate remains historical. A new proof determines whether
the unchanged program qualifies under the new contract. -/
structure Revalidated (old : Prop) (space : List (List E)) (now : List E → Prop)
    (plan : Plan E) (penalty : List E → List Nat) (chosen : List E) : Prop where
  historical : old
  unchanged : now [] ↔ plan.cost = 0
  allRepairs : Minimum space now plan
  selected : Best space now plan penalty chosen

theorem revalidate {old : Prop} {space : List (List E)} {now : List E → Prop}
    {plan : Plan E} {penalty : List E → List Nat} {chosen : List E}
    (prior : old) (empty : [] ∈ space) (proof : Minimum space now plan)
    (pick : RepairSelection.check plan penalty chosen = true) :
    Revalidated old space now plan penalty chosen := by
  have best := RepairSelection.best proof pick
  refine ⟨prior, ?_, proof, best⟩
  constructor
  · intro h
    exact Nat.eq_zero_of_le_zero (proof.lower [] empty h)
  · intro h
    have nil := List.length_eq_zero_iff.mp (best.cost.trans h)
    exact nil ▸ best.valid

end Assurance.RequirementEvolution
