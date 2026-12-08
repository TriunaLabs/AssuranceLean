import AssuranceLean.ProofConstruction
set_option warningAsError true
namespace ConstructionTest
opaque signed : Nat → Prop
opaque approved : Nat → Prop
opaque mayRun : Nat → Prop

section
variable (review : ∀ i, signed i → approved i) (grant : ∀ i, approved i → mayRun i)
include review grant in
theorem from_signature (i : Nat) (s : signed i) : mayRun i := by assurance_search
end

def contract : Assurance.SkillContract Nat Nat Nat :=
  ⟨signed, fun i o => o = i, fun i e => e = i⟩

example : Assurance.Implements contract (fun i => (i, [i])) := by
  assurance_decompose
  · rfl
  · rename_i member
    exact List.mem_singleton.mp member

example (_i : Nat) : True := by
  fail_if_success have : mayRun _i := by assurance_prove
  trivial
end ConstructionTest

