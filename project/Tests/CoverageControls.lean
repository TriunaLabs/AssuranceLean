import AssuranceLean.Coverage

set_option warningAsError true
namespace CoverageControls

def dispatch (n : Nat) : Nat × List Nat := (n, [n])

assurance_effects Delivery where
  input := Nat
  output := Nat
  effect := Nat
  requires fun _ => True
  ensures fun n out => out = n
  permits fun n item => item = n
  using dispatch
  host := "The adapter sends exactly the returned list."

assurance_discharge Delivery.Guarantee proof (by intro _ _; rfl)

-- An open obligation must be visible before certification.
run_cmd
  Lean.Elab.Command.liftTermElabM do
    let report ← Assurance.Language.coverageInventory
    let contracts ← Lean.ofExcept <| report.getObjValAs? (Array Lean.Json) "contracts"
    let item := contracts[0]!
    let goals ← Lean.ofExcept <| item.getObjValAs? (Array Lean.Json) "obligations"
    let established ← Lean.ofExcept <| item.getObjVal? "proof"
    let allowed ← Lean.ofExcept <| goals[1]!.getObjVal? "proof"
    unless established == .null && allowed == .null do
      throwError "incomplete delivery was certified"

assurance_discharge Delivery.Allowed proof (by
  intro n _ e h
  change e ∈ [n] at h
  change e = n
  simpa using h)
assurance_establish Delivery

assurance_requirement ExactDelivery where
  id := "DELIVERY"
  revision := "1"
  description := "Dispatch only the requested value."
  statement := Assurance.EffectProgram.Certified Delivery

assurance_trace deliveryLink from Delivery to ExactDelivery

end CoverageControls
