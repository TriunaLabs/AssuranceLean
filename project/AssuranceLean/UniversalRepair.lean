import AssuranceLean.RequirementCorrectness

set_option warningAsError true
namespace Assurance.UniversalRepair

variable {E : Type} [DecidableEq E]

/-- Canonical order, at most one use of each offered edit. -/
def subsets {α : Type} : List α → List (List α)
  | [] => [[]]
  | e :: rest =>
    let tail := subsets rest
    tail ++ tail.map (e :: ·)

structure Plan (E : Type) where
  cost : Nat
  winners : List (List E)

/-- A failed attempt at proving correctness is never evidence of minimality.
Every cheaper script and every omitted tie must be positively refuted. -/
def check (space : List (List E)) (good bad : List E → Bool) (p : Plan E) : Bool :=
  !p.winners.isEmpty &&
  decide (p.winners = space.filter (fun s => s.length == p.cost && good s)) &&
  space.all fun s => decide (p.cost < s.length) || (s.length == p.cost && good s) || bad s

structure Minimum (space : List (List E)) (correct : List E → Prop) (p : Plan E) : Prop where
  found : p.winners ≠ []
  sound : ∀ s ∈ p.winners, s ∈ space ∧ s.length = p.cost ∧ correct s
  lower : ∀ s ∈ space, correct s → p.cost ≤ s.length
  ties : ∀ s ∈ space, s.length = p.cost → correct s → s ∈ p.winners

theorem minimum {space : List (List E)} {good bad : List E → Bool}
    {correct : List E → Prop} {p : Plan E}
    (yes : ∀ s, good s = true → correct s)
    (no : ∀ s, bad s = true → ¬ correct s)
    (h : check space good bad p = true) : Minimum space correct p := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq] at h
  have classified : ∀ s ∈ space, correct s →
      p.cost < s.length ∨ (s.length = p.cost ∧ good s = true) := by
    intro s hs ok
    exact (h.2 s hs).resolve_right (fun e => no s e ok)
  constructor
  · intro empty
    have := h.1.1
    simp [empty] at this
  · intro s hs
    rw [h.1.2] at hs
    obtain ⟨mem, win⟩ := List.mem_filter.mp hs
    simp only [Bool.and_eq_true, beq_iff_eq] at win
    exact ⟨mem, win.1, yes s win.2⟩
  · intro s hs ok
    rcases classified s hs ok with lt | ⟨eq, _⟩ <;> omega
  · intro s hs eq ok
    have accept := (classified s hs ok).resolve_left (by omega)
    rw [h.1.2]
    exact List.mem_filter.mpr ⟨hs, by simp [accept.1, accept.2]⟩

end Assurance.UniversalRepair
