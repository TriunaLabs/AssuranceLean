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

/-- Compare every supported pin position under the same immutable policy.
    The position in a group identifies the scoped pin, including its revision and digest. -/
def supportMask (rows : List (List Status)) : List (List Bool) :=
  rows.map fun row => row.map (· == .supported)

def rebound (before after : List (List Status)) : Bool :=
  ready before && ready after && decide (supportMask before ≠ supportMask after)

/-- Losing one alternative preserves eligibility when an uncontested backup remains.
    An active challenge on any alternative still vetoes the group. -/
theorem backup_rebinds (others : List Status) (rest : List (List Status))
    (backup : Status.supported ∈ others) (clear : Status.conflicting ∉ others)
    (ok : ∀ row ∈ rest, Status.supported ∈ row ∧ Status.conflicting ∉ row) :
    rebound ((.supported :: others) :: rest) ((.expired :: others) :: rest) = true := by
  simp [rebound, ready_iff, supportMask, backup, clear]
  exact ok

theorem defeated_blocks_rebind (before rest : List (List Status)) (row : List Status)
    (veto : Status.conflicting ∈ row) :
    rebound before (row :: rest) = false := by
  have blocked : ready (row :: rest) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    exact (((ready_iff _).mp h).2 row (by simp)).2 veto
  simp [rebound, blocked]

/-- A local effect requires a fresh approval at this watch generation and exact binding.
    The host provides current identity, time and nonce consumption under its writer lock. -/
def admitLocal (approved current : Nat) (exact unused : Bool)
    (before after : List (List Status)) : Bool :=
  approved == current && exact && unused && ready before && ready after && decide (before = after)

theorem admitLocal_iff (approved current : Nat) (exact unused : Bool)
    (before after : List (List Status)) :
    admitLocal approved current exact unused before after = true ↔
      approved = current ∧ exact = true ∧ unused = true ∧ ready before = true ∧
      ready after = true ∧ before = after := by
  simp [admitLocal, and_assoc]

theorem rebind_fences (approved current : Nat) (exact unused : Bool)
    (before after : List (List Status)) (changed : rebound before after = true) :
    admitLocal approved current exact unused before after = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨_, _, _, _, _, rfl⟩ := (admitLocal_iff ..).mp h
  simp [rebound] at changed

end Assurance.Revalidation
