import AssuranceLean.UniversalRepair

set_option warningAsError true
namespace Assurance.RepairSelection
open UniversalRepair

variable {E : Type} [DecidableEq E]

/-- Compare smaller penalties first, from left to right. The prior synthesis
order breaks an exact tie without adding an objective to the contract. -/
def rank (p : Plan E) (penalty : List E → List Nat) (s : List E) : List Nat :=
  penalty s ++ [p.winners.idxOf s]

def check (p : Plan E) (penalty : List E → List Nat) (s : List E) : Bool :=
  decide (s ∈ p.winners) &&
    p.winners.all fun other => decide (¬ rank p penalty other < rank p penalty s)

structure Best (space : List (List E)) (correct : List E → Prop)
    (p : Plan E) (penalty : List E → List Nat) (s : List E) : Prop where
  offered : s ∈ space
  valid : correct s
  cost : s.length = p.cost
  minimum : ∀ t ∈ space, correct t → s.length ≤ t.length
  preferred : ∀ t ∈ space, correct t → t.length = s.length →
    ¬ rank p penalty t < rank p penalty s

/-- Completeness of the earlier minimum proof is essential. It lets us
quantify over every equally cheap correct script in the original space. -/
theorem best {space : List (List E)} {correct : List E → Prop} {p : Plan E}
    {penalty : List E → List Nat} {s : List E}
    (prior : Minimum space correct p) (h : check p penalty s = true) :
    Best space correct p penalty s := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨offered, cost, valid⟩ := prior.sound s h.1
  refine ⟨offered, valid, cost, ?_, ?_⟩
  · intro t member ok
    rw [cost]
    exact prior.lower t member ok
  · intro t member ok same
    exact h.2 t (prior.ties t member (same.trans cost) ok)

end Assurance.RepairSelection
