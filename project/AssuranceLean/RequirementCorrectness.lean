import AssuranceLean.UniversalTransfer

set_option warningAsError true

namespace Assurance.RequirementCorrectness
open UniversalTransfer

variable {S T I O X : Type}

/-- Full trace refinement of a deterministic requirements machine. -/
def Meets (spec : T → I → O × T) (impl : S → I → O × S) (start : T) (init : S) :=
  ∀ calls, trace impl init calls = trace spec start calls

theorem transfer {L : Type} {spec : T → I → O × T}
    {left : L → I → O × L} {right : S → I → O × S}
    {x : L} {y : S} {t : T} (h : Equivalent left right x y) :
    Meets spec left t x ↔ Meets spec right t y := by
  constructor
  · exact fun ok calls => (h calls).symm.trans (ok calls)
  · exact fun ok calls => (h calls).trans (ok calls)

/-- An invariant need only hold on reachable states, including rejected calls. -/
theorem inductive_check (spec impl : S → I → O × S) (inv : S → Prop)
    (preserves : ∀ s, inv s → ∀ i, inv (spec s i).2)
    (agrees : ∀ s, inv s → ∀ i, impl s i = spec s i)
    {start : S} (init : inv start) : Meets spec impl start start := by
  apply of_simulation impl spec (fun s t => inv t ∧ s = t)
  · rintro s t ⟨h, rfl⟩ i
    rw [agrees s h i]
    exact ⟨rfl, preserves s h i, rfl⟩
  · exact ⟨init, rfl⟩

/-- One differing projection refutes the full contract. A matching
projection would be insufficient to prove universal correctness. -/
theorem counterexample {spec : T → I → O × T} {impl : S → I → O × S}
    {t : T} {s : S} (observe : O → X) (calls : List I)
    (h : (trace impl s calls).map observe ≠ (trace spec t calls).map observe) :
    ¬ Meets spec impl t s :=
  fun ok => h (congrArg (List.map observe) (ok calls))

end Assurance.RequirementCorrectness
