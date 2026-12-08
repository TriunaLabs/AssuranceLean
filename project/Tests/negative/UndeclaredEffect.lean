import AssuranceLean
open Assurance
assurance_contract onlyAudit (Nat) (Nat)
  requires (fun _ => True)
  ensures (fun _ o => o.effects = ["audit"])
assurance_certify invalid for onlyAudit using (fun n => ⟨n, ["debug", "audit"]⟩)
  proof (by intro _ _; change ["debug", "audit"] = ["audit"]; decide)
