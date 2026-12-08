import AssuranceAgent.Goals
set_option warningAsError true
open Assurance AssuranceLib AgentGoals

theorem cannot_isolate_overwritten_cell : ¬ OverlappingWrite := by
  intro claim
  have impossible : (1 : Nat) = 0 := claim (fun _ => 0) 0 1
  contradiction

theorem historical_trust_cannot_imply_live_authority : ¬ MissingLease := by
  intro claim
  let sc : Scope := ⟨1,2,3⟩
  let lease : Lease := ⟨sc,0,1⟩
  have auth := claim (fun _ => True) lease sc 1 ⟨trivial⟩
  have impossible : 1 < 1 := auth.current.2.2
  omega
