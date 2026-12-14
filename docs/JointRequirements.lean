import AssuranceLean

set_option warningAsError true
namespace JointRequirements

-- Each funded lot supplies ten units. The allocator returns inspection and calibration units.
abbrev Allocator := Nat → Nat × Nat

def allocate (lots : Nat) : Nat × Nat := (6 * lots, 4 * lots)

assurance_requirement Inspection for Allocator on Nat where
  id := "INSPECTION" revision := "1"
  description := "Fund at least six inspection units per lot."
  statement := fun f n => 6 * n ≤ (f n).1

assurance_requirement CalibrationV1 for Allocator on Nat where
  id := "CALIBRATION" revision := "1"
  description := "Fund at least four calibration units per lot."
  statement := fun f n => 4 * n ≤ (f n).2

assurance_requirement CalibrationV2 for Allocator on Nat where
  id := "CALIBRATION" revision := "2"
  description := "Fund at least five calibration units per lot."
  statement := fun f n => 5 * n ≤ (f n).2

assurance_requirement Budget for Allocator on Nat where
  id := "BUDGET" revision := "1"
  description := "Spend at most ten units per lot in total."
  statement := fun f n => (f n).1 + (f n).2 ≤ 10 * n

assurance_requirement_set Baseline for Allocator on Nat where
  id := "FUNDING" revision := "1" members := [Inspection, CalibrationV1, Budget]

assurance_requirement_set Proposed for Allocator on Nat where
  id := "FUNDING" revision := "2" members := [Inspection, CalibrationV2, Budget]

#eval Assurance.RequirementSet.changes Baseline Proposed
#guard Assurance.RequirementSet.changes Baseline Proposed == ["changed CALIBRATION@1 → CALIBRATION@2"]

def positiveFunding (f : Allocator) (lots : Nat) := 0 < (f lots).1 ∧ 0 < (f lots).2

assurance_assessment Original of Baseline using allocate where
  scenario := 1
  applies := fun n => 0 < n
  succeeds := positiveFunding

assurance_discharge Original.Meets proof (by
  intro n
  change Assurance.RequirementSet.HoldsAt Baseline allocate n
  simp [Assurance.RequirementSet.HoldsAt, Baseline, Inspection, CalibrationV1, Budget, allocate]
  omega)

assurance_discharge Baseline.Feasible proof
  (Assurance.RequirementAssessment.feasible_of_meets Original Original.Meets.checked)

assurance_discharge Original.Applicable proof (by change 0 < 1; decide)
assurance_discharge Original.Progress proof (by
  intro n hn
  change 0 < n at hn
  change 0 < 6 * n ∧ 0 < 4 * n
  omega)

#assurance_review Original
assurance_find_conflict BaselineCore for Original

def refuse : Allocator := fun _ => (0, 0)
assurance_assessment Refusal of Baseline using refuse where
  scenario := 1
  applies := fun n => 0 < n
  succeeds := positiveFunding

assurance_discharge Refusal.Fails proof (by
  intro h
  have impossible : 6 ≤ 0 := h 1 Inspection (by simp [Baseline])
  omega)

#assurance_review Refusal

assurance_assessment Revised of Proposed using allocate where
  scenario := 1
  applies := fun n => 0 < n
  succeeds := positiveFunding

-- No evidence submitted yet. Both the set and this implementation start unresolved.
#assurance_review Revised

assurance_find_conflict FundingCore for Revised

assurance_discharge Revised.ConflictAt proof
  (Assurance.RequirementAssessment.conflictAt_of_core Revised FundingCore.checked)

assurance_discharge Proposed.Conflict proof
  (Assurance.RequirementAssessment.conflict_of_case Revised Revised.ConflictAt.checked)

-- Removing inspection permits (0,5), removing calibration permits (6,4),
-- and removing the budget permits (6,5), all scaled by the number of lots.
assurance_discharge Proposed.MinimalConflict proof (by
  refine ⟨Proposed.Conflict.checked, ?_⟩
  intro omitted hm
  change omitted ∈ [Inspection, CalibrationV2, Budget] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · refine ⟨fun n => (0, 5*n), ?_⟩
    intro n
    simp [Proposed, Inspection, CalibrationV2, Budget]
    omega
  · refine ⟨allocate, ?_⟩
    intro n
    simp [Proposed, Inspection, CalibrationV2, Budget, allocate]
    omega
  · refine ⟨fun n => (6*n, 5*n), ?_⟩
    intro n
    simp [Proposed, Inspection, CalibrationV2, Budget])

#assurance_review Revised

end JointRequirements
