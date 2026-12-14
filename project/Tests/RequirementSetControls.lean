import AssuranceLean

set_option warningAsError true
namespace SetControls

assurance_requirement R for Bool on Unit where
  id := "R" revision := "1" description := "Return true." statement := fun b _ => b = true

assurance_requirement S for Bool on Unit where
  id := "S" revision := "1" description := "Return false." statement := fun b _ => b = false

assurance_requirement_set Single for Bool on Unit where
  id := "B" revision := "1" members := [R]

assurance_requirement_set Both for Bool on Unit where
  id := "B" revision := "2" members := [R, S]

assurance_requirement NewR for Bool on Unit where
  id := "R" revision := "2" description := "Return false." statement := fun b _ => b = false

/-- is false -/
#guard_msgs (substring := true) in
assurance_requirement_set Duplicate for Bool on Unit where
  id := "B" revision := "bad" members := [R, NewR]

#guard Assurance.RequirementSet.changes Single Both == ["added S@1"]
#guard Assurance.RequirementSet.changes Both Single == ["removed S@1"]
#guard (Assurance.RequirementSet.changes Both Both).isEmpty

-- No applicable inputs. The universal conditional can still be proved.
assurance_assessment Vacuous of Single using false where
  scenario := ()
  applies := fun _ => False
  succeeds := fun b _ => b = true

assurance_discharge Vacuous.Progress proof (fun _ h => False.elim h)
example : ¬ Vacuous.Applicable := id
assurance_discharge Vacuous.Fails proof (by
  intro h
  exact Bool.noConfusion (show false = true from h () R (by simp [Single])))

/--
info: B@1 [R@1]
Set: UNRESOLVED
Implementation assessment SetControls.Vacuous: FAILS by SetControls.Vacuous.Fails.checked
Scenario PUnit.unit: UNRESOLVED
Applicability: UNRESOLVED
Conditional progress: CHECKED by SetControls.Vacuous.Progress.checked
Progress at this applicable scenario: UNRESOLVED
-/
#guard_msgs in
#assurance_review Vacuous

assurance_assessment Opposed of Both using true where
  scenario := ()
  applies := fun _ => True
  succeeds := fun b _ => b = true

assurance_discharge Opposed.ConflictAt proof (by
  rintro ⟨b, h⟩
  have ht : b = true := h R (by simp [Both])
  have hf : b = false := h S (by simp [Both])
  exact Bool.noConfusion (ht.symm.trans hf))

/--
info: B@2 [R@1, S@1]
Set: CONFLICT by SetControls.Opposed.ConflictAt.checked
Implementation assessment SetControls.Opposed: FAILS by SetControls.Opposed.ConflictAt.checked
Scenario PUnit.unit: CONFLICT by SetControls.Opposed.ConflictAt.checked
Applicability: UNRESOLVED
Conditional progress: UNRESOLVED
Progress at this applicable scenario: UNRESOLVED
-/
#guard_msgs in
#assurance_review Opposed

-- A conventional theorem name alone cannot change the meaning of an assessment.
def Forged : Assurance.RequirementAssessment Single := Vacuous
def Forged.Meets : Prop := True
theorem Forged.Meets.checked : Forged.Meets := trivial

/-- error: SetControls.Forged.Meets differs from the assessment obligation -/
#guard_msgs in
#assurance_review Forged

axiom unjustifiedConflict : Single.Conflict
theorem Single.Conflict.checked : Single.Conflict := unjustifiedConflict

/-- error: SetControls.Single.Conflict.checked depends on disallowed axiom SetControls.unjustifiedConflict -/
#guard_msgs in
#assurance_review Vacuous

end SetControls

namespace ConflictSearchControls

assurance_requirement Floor for Nat on Nat where
  id := "MIN" revision := "3" description := "At least the requested number."
  statement := fun value requested => requested ≤ value

assurance_requirement Cap for Nat on Nat where
  id := "MAX" revision := "1" description := "At most three."
  statement := fun value _ => value ≤ 3

assurance_requirement Other for Nat on Nat where
  id := "OTHER" revision := "2" description := "At most fifty."
  statement := fun value _ => value ≤ 50

assurance_requirement_set Limits for Nat on Nat where
  id := "LIMITS" revision := "3" members := [Other, Cap, Floor]

assurance_assessment Four of Limits using 0 where
  scenario := 4
  applies := fun _ => True
  succeeds := fun _ _ => True

/-- info: Four at 4: CONFLICT [MAX@1, MIN@3] by FourCore.checked -/
#guard_msgs in
assurance_find_conflict FourCore for Four

-- The certificate type identifies the exact subset and the assessment it belongs to.
example : Assurance.RequirementAssessment.ConflictCore Four [Cap, Floor] := FourCore.checked
example : Four.ConflictAt :=
  Assurance.RequirementAssessment.conflictAt_of_core Four FourCore.checked

assurance_assessment Three of Limits using 0 where
  scenario := 3
  applies := fun _ => True
  succeeds := fun _ _ => True

/-- info: Three at 3: UNRESOLVED (no conflict proof found) -/
#guard_msgs in
assurance_find_conflict ThreeCore for Three

-- This implementation fails, but value three satisfies all three rules at this input.
example : ¬ Three.ConflictAt := by
  intro h
  apply h
  exact ⟨3, by simp [Assurance.RequirementSet.HoldsAt, Limits, Three, Other, Cap, Floor]⟩

-- A simplification rule can propose a contradiction. The certificate must pass the axiom audit.
axiom externalClaim : Prop
axiom denyExternalClaim : externalClaim = False
attribute [local simp] denyExternalClaim

assurance_requirement External for Nat on Nat where
  id := "EXT" revision := "1" description := "An external assertion."
  statement := fun _ _ => externalClaim

assurance_requirement_set ExternalSet for Nat on Nat where
  id := "ASSUMED" revision := "1" members := [External]

assurance_assessment ExternalCase of ExternalSet using 0 where
  scenario := 1
  applies := fun _ => True
  succeeds := fun _ _ => True

/-- ExternalCore.checked depends on disallowed axiom -/
#guard_msgs (substring := true) in
assurance_find_conflict ExternalCore for ExternalCase

end ConflictSearchControls
