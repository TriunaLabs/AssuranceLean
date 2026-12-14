import AssuranceLean.RequirementSets
import Lean.Util.FoldConsts

set_option warningAsError true
open Lean Elab Command Meta

namespace Assurance.Language

private def versionFields (name family : Name) : MetaM (List (String × Json)) := do
  let obj := mkConst name
  let id ← literalField (family ++ `id) obj
  let rev ← literalField (family ++ `revision) obj
  return [("name", toJson name.toString), ("id", toJson id), ("revision", toJson rev)]

/-- Reduce only the record projection, retaining the identity of the implementation. -/
private def implementation (name projection : Name) : MetaM Json := do
  forallTelescope (← getConstInfo name).type fun args _ => do
    let field ← mkAppM projection #[mkAppN (mkConst name) args]
    let some proj ← reduceProjOf? field (fun _ => true) | throwError "invalid projection {projection}"
    let value := (← reduceProj? proj).getD proj
    let dependencies := value.getUsedConstants.map Name.toString
    return Json.mkObj [("expression", toJson (← ppExpr value).pretty),
      ("dependencies", toJson dependencies)]

private def checkedGoal (goal theoremName : Name) : MetaM Json := do
  if !(← getEnv).contains theoremName then return Json.null
  auditNamedProof theoremName goal
  return toJson theoremName.toString

private def contractInfo (name family : Name) : MetaM Json := do
  let (first, second, conclusion) ← goals name
  let projection := if family == ``Assurance.Workflow then `transition
    else if family == ``Assurance.Observation then `classify else `run
  let obligations ← [first, second].mapM fun goal => do
    return Json.mkObj [("goal", toJson goal.toString),
      ("proof", ← checkedGoal goal (goal ++ `checked))]
  let some host := getStringValue? (← whnf (mkConst (name ++ `hostPremise)))
    | throwError "missing host premise for {name}"
  return Json.mkObj [("name", toJson name.toString), ("family", toJson family.toString),
    ("implementation", ← implementation name (family ++ projection)), ("hostPremise", toJson host),
    ("obligations", toJson obligations), ("goal", toJson conclusion.toString),
    ("proof", ← checkedGoal conclusion (name ++ `checked))]

private def traceInfo (link model req : Name) : MetaM Json := do
  let (_, _, guarantee) ← goals model
  let certified := model ++ `checked
  auditNamedProof certified guarantee
  let .thmInfo info ← getConstInfo link | throwError "invalid trace {link}"
  let statement ← mkAppM ``Assurance.Requirement.statement #[mkConst req]
  unless info.type == statement && (← isDefEq (mkConst guarantee) statement) &&
      info.value.getUsedConstantsAsSet.contains certified do
    throwError "trace {link} does not link {model} to {req}"
  auditAxioms link
  return Json.mkObj [("proof", toJson link.toString), ("contract", toJson model.toString),
    ("requirement", toJson req.toString)]

private def evidenceFields (name family : Name) (fields : List Name) : MetaM Json := do
  let items ← fields.mapM fun field => do
    let result ← evidence (mkConst name) family field
    return (field.toString, toJson (result.map Name.toString))
  return Json.mkObj items

/-- Collect checked declarations from the current module and its transitive imports. -/
def coverageInventory : MetaM Json := do
  let mut requirements := #[]
  let mut bundles := #[]
  let mut assessments := #[]
  let mut contracts := #[]
  let mut links := #[]
  for entry in coverageEntries.getState (← getEnv) do
    match entry with
    | .requirement n | .rule n =>
      let family := match entry with
        | .requirement _ => ``Assurance.Requirement
        | _ => ``Assurance.RequirementRule
      let desc ← literalField (family ++ `description) (mkConst n)
      requirements := requirements.push <| Json.mkObj <| (← versionFields n family) ++
        [("description", toJson desc), ("family", toJson family.toString)]
    | .contract n family => contracts := contracts.push (← contractInfo n family)
    | .trace n model req => links := links.push (← traceInfo n model req)
    | .bundle n =>
      let members ← mkAppM ``Assurance.RequirementSet.members #[mkConst n]
      let some rules ← getListLit? (← whnf members) | throwError "missing members for {n}"
      let names ← rules.mapM fun rule => do
        let some r := rule.constName? | throwError "unnamed member in {n}"
        return r.toString
      let proofs ← evidenceFields n ``Assurance.RequirementSet [`Feasible, `Conflict, `MinimalConflict]
      bundles := bundles.push <| Json.mkObj <| (← versionFields n ``Assurance.RequirementSet) ++
        [("members", toJson names), ("proofs", proofs)]
    | .assessment n =>
      let_expr Assurance.RequirementAssessment _ _ bundle ← (← getConstInfo n).type
        | throwError "invalid assessment {n}"
      let some b := bundle.constName? | throwError "unnamed set for {n}"
      let proofs ← evidenceFields n ``Assurance.RequirementAssessment
        [`Meets, `Fails, `Applicable, `Progress, `ConflictAt]
      assessments := assessments.push <| Json.mkObj [("name", toJson n.toString),
        ("set", toJson b.toString), ("proofs", proofs),
        ("implementation", ← implementation n ``Assurance.RequirementAssessment.implementation)]
  return Json.mkObj [("requirements", Json.arr requirements), ("sets", Json.arr bundles),
    ("assessments", Json.arr assessments), ("contracts", Json.arr contracts), ("links", Json.arr links)]

elab "#assurance_coverage" : command => liftTermElabM do
  logInfo (← coverageInventory).compress

end Assurance.Language
