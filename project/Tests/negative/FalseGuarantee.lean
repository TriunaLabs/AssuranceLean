import AssuranceLean
open Assurance
assurance_contract bad (Nat) (Nat)
  requires (fun _ => True)
  ensures (fun n o => o.value = n + 1)
assurance_certify invalid for bad using (fun n => ⟨n, []⟩)
  proof (by intro n _; change n = n + 1; rfl)
