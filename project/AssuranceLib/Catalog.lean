import AssuranceLean.ProofConstruction
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts
open Lean Elab Command Meta
/-- Export the active rule set with actual kernel types, proof dependencies, axioms and usage notes. -/
elab "#assurance_catalog" : command => liftTermElabM do
  let mut rows := #[]
  for name in (← labelled `assurance_rule) do
    let info ← getConstInfo name
    let some notes ← findDocString? (← getEnv) name | throwError "rule {name} needs usage notes"
    let deps := info.getUsedConstantsAsSet.toList.map Name.toString
    let axioms ← collectAxioms name
    rows := rows.push <| Json.mkObj [("name", toJson name.toString),
      ("type", toJson (← ppExpr info.type).pretty), ("usage", toJson notes),
      ("directDependencies", toJson deps.mergeSort), ("axioms", toJson (axioms.map Name.toString))]
  IO.println (Json.arr rows).compress


