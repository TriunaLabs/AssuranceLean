import AssuranceLean.RequirementEvolution

set_option warningAsError true
namespace Assurance.RequirementDiscovery

variable {C I E : Type} [DecidableEq C]

/-- A certificate for all bundles of proposed permissions. A singleton
counterexample is enough to break any bundle admitting that history. The
converse needs a proof for histories mixing all remaining permissions. -/
structure Discovery (meets : I → List C → Prop) (source : I) (broken : List C)
    (edit : I → List E → I) (patch : List E) : Prop where
  unaffected : ∀ grants, (∀ c ∈ broken, c ∉ grants) → meets source grants
  fails : ∀ grants, ∀ c ∈ broken, c ∈ grants → ¬ meets source grants
  repaired : ∀ grants, meets (edit source patch) grants
  small : patch.length ≤ 1

def choose (broken grants : List C) (patch : List E) : List E :=
  if broken.any (grants.contains ·) then patch else []

/-- Minimum cardinality even when other single edits could tie. -/
theorem minimum {meets : I → List C → Prop} {source : I} {broken : List C}
    {edit : I → List E → I} {patch : List E}
    (cert : Discovery meets source broken edit patch) (nil : edit source [] = source)
    (grants : List C) :
    meets (edit source (choose broken grants patch)) grants ∧
    ∀ es, meets (edit source es) grants → (choose broken grants patch).length ≤ es.length := by
  unfold choose
  split
  · rename_i hit
    obtain ⟨c, hc, used⟩ := List.any_eq_true.mp hit
    refine ⟨cert.repaired grants, ?_⟩
    intro es ok
    cases es with
    | nil => rw [nil] at ok; exact False.elim (cert.fails grants c hc (by simpa using used) ok)
    | cons e es => exact Nat.le_trans cert.small (by simp)
  · rename_i clean
    rw [nil]
    refine ⟨cert.unaffected grants ?_, fun _ _ => Nat.zero_le _⟩
    intro c hc mem
    exact clean (List.any_eq_true.mpr ⟨c, hc, by simpa using mem⟩)

end Assurance.RequirementDiscovery
