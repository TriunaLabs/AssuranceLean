import AssuranceLib
set_option warningAsError true
open Assurance AssuranceLib

section
variable {R : Lease → Prop} {l : Lease} {s : Scope} {n : Nat}
example (a : Attested R l) (b : Applicable l s n) : Authority R l s n := by assurance_search
example (a : Attested R l) (b : Applicable l s n) : Authority R l s n ∧ Applicable l s n := by
  assurance_prove
attribute [-assurance_rule] scoped_authority in
example (a : Attested R l) (b : Applicable l s n) : Authority R l s n := by
  fail_if_success assurance_search
  exact scoped_authority a b
end

example : writeCell (fun _ : Nat => 0) 3 9 4 = 0 := by decide
example : writeCell (fun _ : Nat => 0) 3 9 3 ≠ 0 := by decide
example : writeCell (writeCell (fun _ : Nat => 0) 1 2) 1 3 1 ≠
          writeCell (writeCell (fun _ : Nat => 0) 1 3) 1 2 1 := by decide
example : ¬ Noninterfering (fun _ : Bool => ()) id (fun secret => secret) := by
  intro leak
  have := leak true false rfl
  contradiction
example : Nat.succ (Nat.succ 0) ≠ Nat.succ 0 := by decide
example : ¬ Applicable ⟨⟨1, 2, 3⟩, 4, 8⟩ ⟨1, 2, 3⟩ 8 := by decide

def incSpec : SkillContract Nat Nat Nat := ⟨fun _ => True, fun x y => y = x+1, fun _ _ => False⟩
def incSkill (x : Nat) : Nat × List Nat := (x+1, [])
theorem inc_ok : Implements incSpec incSkill := by
  assurance_decompose
  · rfl
  · simp [incSkill] at *
def twiceSpec : SkillContract Nat Nat Nat := ⟨fun _ => True, fun i o => o = i+2, fun _ _ => False⟩
example : Implements twiceSpec (chain incSkill incSkill) := by
  apply chain_skills inc_ok inc_ok <;> simp [incSpec, twiceSpec] <;> omega
example : ¬ Implements incSpec (fun i => (i+1, [0])) := by
  intro impl
  exact impl.effects 0 trivial 0 (by simp)

example {a b : Bool} {p q : Prop} (ha : a = true → p) (hb : b = true → q)
    (yes : (a && b) = true) : p ∧ q := by assurance_search
example : ¬ ((true && false) = true) := by decide


example : fromEvidence [0] (fun _ : Nat => false) id ≠
    fromEvidence [0] (fun _ : Nat => true) id := by decide
example : Implements incSpec incSkill :=
  refine_skill inc_ok (fun _ h => h) (fun _ _ _ h => h) (fun _ _ _ h => h)
