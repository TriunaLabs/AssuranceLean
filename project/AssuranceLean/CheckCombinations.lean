import AssuranceLean.RequirementGeneration

set_option warningAsError true
namespace Assurance.CheckCombinations

/-- Each location can enforce one independently necessary condition.
Other locations may be redundant consequences of the contract. -/
structure Catalog (S E : Type) where
  locations : List S
  conditions : List E
  role : S → Option E

variable {S E : Type} [DecidableEq S] [DecidableEq E] (c : Catalog S E)

def cut (e : E) := c.locations.filter fun s => c.role s == some e

def gaps (lost : List S) := c.conditions.filter fun e => (cut c e).all (lost.contains ·)

def Covered (lost restored : List S) :=
  ∀ e ∈ c.conditions, ∃ s ∈ cut c e, s ∉ lost ∨ s ∈ restored

omit [DecidableEq S] in
theorem inCut {e : E} {s : S} : s ∈ cut c e ↔ s ∈ c.locations ∧ c.role s = some e := by
  simp [cut]

theorem inGaps {e : E} {lost : List S} :
    e ∈ gaps c lost ↔ e ∈ c.conditions ∧ cut c e ⊆ lost := by
  simp [gaps, List.all_eq_true, List.subset_def]

theorem criterion (lost restored : List S) :
    Covered c lost restored ↔ ∀ e ∈ gaps c lost, ∃ s ∈ cut c e, s ∈ restored := by
  constructor
  · intro ok e h
    obtain ⟨member, sub⟩ := (inGaps c).mp h
    obtain ⟨s, hs, h⟩ := ok e member
    exact ⟨s, hs, h.resolve_left (fun no => no (sub hs))⟩
  · intro ok e h
    by_cases sub : cut c e ⊆ lost
    · obtain ⟨s, hs, hr⟩ := ok e ((inGaps c).mpr ⟨h, sub⟩)
      exact ⟨s, hs, Or.inr hr⟩
    · apply Classical.byContradiction
      intro no
      exact sub (fun s hs => Classical.byContradiction fun hn => no ⟨s, hs, Or.inl hn⟩)

def MinimalLoss (lost : List S) :=
  ¬ Covered c lost [] ∧ ∀ sub, sub ⊆ lost → ¬ lost ⊆ sub → Covered c sub []

theorem failure (lost : List S) :
    ¬ Covered c lost [] ↔ ∃ e ∈ c.conditions, cut c e ⊆ lost := by
  simp [criterion, inGaps]

/-- No proper subset of a cut fails. Every failing mask contains a cut. -/
theorem minimalLoss (live : Covered c [] []) (lost : List S) :
    MinimalLoss c lost ↔ ∃ e ∈ c.conditions, cut c e ⊆ lost ∧ lost ⊆ cut c e := by
  constructor
  · rintro ⟨bad, minimal⟩
    obtain ⟨e, he, sub⟩ := (failure c lost).mp bad
    exact ⟨e, he, sub, Classical.byContradiction fun no =>
      (failure c _).mpr ⟨e, he, List.Subset.refl _⟩ (minimal _ sub no)⟩
  · rintro ⟨e, he, first, second⟩
    refine ⟨(failure c _).mpr ⟨e, he, first⟩, ?_⟩
    intro sub hs small
    apply Classical.byContradiction
    intro bad
    obtain ⟨other, ho, hsub⟩ := (failure c _).mp bad
    obtain ⟨x, hx, _⟩ := live other ho
    have eq : other = e := Option.some.inj
      (((inCut c).mp hx).2.symm.trans ((inCut c).mp (second (hs (hsub hx)))).2)
    subst other
    exact small (fun _ h => hsub (second h))

def choose (lost : List S) := (gaps c lost).filterMap fun e => (cut c e).head?

theorem minimum (live : Covered c [] []) (distinct : c.conditions.Nodup) (lost : List S) :
    choose c lost ⊆ lost ∧ Covered c lost (choose c lost) ∧
    (choose c lost).length = (gaps c lost).length ∧
    ∀ es, Covered c lost es → (gaps c lost).length ≤ es.length := by
  have lower (es : List S) (ok : Covered c lost es) :
      (gaps c lost).length ≤ es.length := by
    have sub : gaps c lost ⊆ es.filterMap c.role := by
      intro e h
      obtain ⟨s, hs, mem⟩ := (criterion c lost es).mp ok e h
      exact List.mem_filterMap.mpr ⟨s, mem, ((inCut c).mp hs).2⟩
    exact Nat.le_trans (List.Nodup.length_le_of_subset (distinct.filter _) sub)
      (List.length_filterMap_le _ _)
  have ok : Covered c lost (choose c lost) := by
    apply (criterion c _ _).mpr
    intro e h
    obtain ⟨x, hx, _⟩ := live e ((inGaps c).mp h).1
    cases eq : cut c e with
    | nil => simp [eq] at hx
    | cons y ys => exact ⟨y, by simp, List.mem_filterMap.mpr ⟨e, h, by simp [eq]⟩⟩
  refine ⟨?_, ok, Nat.le_antisymm (List.length_filterMap_le _ _) (lower _ ok), lower⟩
  intro s hs
  obtain ⟨e, he, head⟩ := List.mem_filterMap.mp hs
  apply ((inGaps c).mp he).2
  cases eq : cut c e <;> simp [eq] at head <;> simp [head]

end Assurance.CheckCombinations
