import AssuranceLean.Revalidation

set_option warningAsError true
namespace Assurance.Revalidation

/-- At a fixed journal prefix a worker need only visit starts and expiries in (lo, hi]. -/
def crosses (lo hi : Nat) (f : Fact) : Prop :=
  (lo < f.start ∧ f.start ≤ hi) ∨ (lo < f.expiry ∧ f.expiry ≤ hi)

theorem stable_between (p : Pin) (cutoff lo hi : Nat) (facts : List Fact) (order : lo ≤ hi)
    (quiet : ∀ f ∈ visible p cutoff facts, ¬crosses lo hi f) :
    status p cutoff lo facts = status p cutoff hi facts := by
  have starts (f : Fact) (mem : f ∈ visible p cutoff facts) : f.start ≤ lo ↔ f.start ≤ hi := by
    have h := quiet f mem
    unfold crosses at h
    omega
  have ends (f : Fact) (mem : f ∈ visible p cutoff facts) : f.expiry ≤ lo ↔ f.expiry ≤ hi := by
    have h := quiet f mem
    unfold crosses at h
    omega
  have live (k : Kind) :
      (∃ f ∈ visible p cutoff facts, f.kind = k ∧ f.start ≤ lo ∧ lo < f.expiry) ↔
      (∃ f ∈ visible p cutoff facts, f.kind = k ∧ f.start ≤ hi ∧ hi < f.expiry) := by
    apply exists_congr
    intro f
    by_cases mem : f ∈ visible p cutoff facts
    · simp only [starts f mem, ← Nat.not_le, ends f mem]
    · simp [mem]
  have retiredSame :
      (∃ f ∈ visible p cutoff facts, f.kind = .retire ∧ f.start ≤ lo) ↔
      (∃ f ∈ visible p cutoff facts, f.kind = .retire ∧ f.start ≤ hi) := by
    apply exists_congr
    intro f
    by_cases mem : f ∈ visible p cutoff facts
    · rw [starts f mem]
    · simp [mem]
  have expiredSame :
      (∃ f ∈ visible p cutoff facts, f.kind = .support ∧ f.expiry ≤ lo) ↔
      (∃ f ∈ visible p cutoff facts, f.kind = .support ∧ f.expiry ≤ hi) := by
    apply exists_congr
    intro f
    by_cases mem : f ∈ visible p cutoff facts
    · rw [ends f mem]
    · simp [mem]
  simp only [status, List.any_eq_true, active, retired, decide_eq_true_eq, live, retiredSame, expiredSame]

/-- A change in a decision's readiness needs a boundary on at least one of its own pins. -/
theorem ready_stable_between (groups : List (List Pin)) (cutoff lo hi : Nat) (facts : List Fact)
    (order : lo ≤ hi)
    (quiet : ∀ g ∈ groups, ∀ p ∈ g, ∀ f ∈ visible p cutoff facts, ¬crosses lo hi f) :
    ready (groups.map fun g => g.map fun p => status p cutoff lo facts) =
    ready (groups.map fun g => g.map fun p => status p cutoff hi facts) := by
  apply congrArg ready
  apply List.map_congr_left
  intro g hg
  apply List.map_congr_left
  intro p hp
  exact stable_between p cutoff lo hi facts order (quiet g hg p hp)

end Assurance.Revalidation
