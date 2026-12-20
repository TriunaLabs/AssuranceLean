import Lean
import Lean.Util.FoldConsts
import Lean.Util.CollectAxioms

set_option warningAsError true
open Lean Meta

namespace Assurance

/-- Export the elaborated types and bodies reachable from the selected declarations.
    Edges crossing the scope boundary are recorded, but traversal stops there. -/
def dependencyGraph (roots scopes : Array Name) : MetaM Json := do
  let mut todo := roots
  let mut seen : NameSet := {}
  let mut rows := #[]
  while !todo.isEmpty do
    let name := todo.back!
    todo := todo.pop
    if seen.contains name then continue
    seen := seen.insert name
    let info ← getConstInfo name
    let body := info.value? (allowOpaque := true)
    let typeRefs := info.type.getUsedConstants
    let bodyRefs := (body.map Expr.getUsedConstants).getD #[]
    for ref in typeRefs ++ bodyRefs do
      if scopes.any (·.isPrefixOf ref) then todo := todo.push ref
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .axiomInfo _ => "axiom"
      | .defnInfo _ => "definition"
      | _ => "declaration"
    let axioms ← if roots.contains name then collectAxioms name else pure #[]
    rows := rows.push <| Json.mkObj [
      ("name", toJson name.toString), ("kind", toJson kind),
      ("type", toJson (reprStr info.type)), ("body", toJson (body.map reprStr)),
      ("typeRefs", toJson (typeRefs.map Name.toString)),
      ("bodyRefs", toJson (bodyRefs.map Name.toString)),
      ("axioms", toJson (axioms.toList.map Name.toString).mergeSort)]
  return Json.arr rows

end Assurance

open Lean.Elab Command

/-- Select the roots and namespaces in a project-specific inspection file. -/
elab "#assurance_dependencies " "[" names:ident,+ "]" " within " "[" scopes:ident,+ "]" :
    command => liftTermElabM do
  let roots ← names.getElems.mapM fun n => do realizeGlobalConstNoOverloadWithInfo n
  let graph ← Assurance.dependencyGraph roots (scopes.getElems.map (·.getId))
  IO.println graph.compress
