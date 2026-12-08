import AssuranceLean
open Assurance

assurance_contract inc (Nat) (Nat)
  requires (fun _ => True)
  ensures (fun n o => o.value = n + 1 ∧ o.effects = ["inc"])
assurance_certify incVerified for inc using (fun n => ⟨n + 1, ["inc"]⟩)
  proof (by intro n _; exact ⟨rfl, rfl⟩)

def incrementValue (n : Nat) : Nat := (incVerified.run n).value
