import AssuranceLib
open Lean Elab Command Tactic Meta
set_option warningAsError true

private def event (fields : List (String × Json)) : CoreM Unit := do
  IO.println ("AGENT " ++ (Json.mkObj fields).compress)

/-- Preserve failed trials in the transcript even when Lean backtracks to another recipe. -/
elab "agent_trial " n:num " (" body:tacticSeq ")" : tactic => do
  try
    evalTactic body
    unless (← getUnsolvedGoals).isEmpty do throwError "recipe left unsolved obligations"
    event [("trial", toJson n.getNat), ("closed", true)]
  catch ex =>
    event [("trial", toJson n.getNat), ("closed", false),
           ("diagnostic", toJson (← ex.toMessageData.toString))]
    throw ex

/-- The exact independently declared target, actual proof term dependencies and axiom closure. -/
elab "#agent_receipt " n:ident " against " g:ident : command => liftTermElabM do
  let name ← realizeGlobalConstNoOverloadWithInfo n
  let goal ← realizeGlobalConstNoOverloadWithInfo g
  let .thmInfo th ← getConstInfo name | throwError "expected a theorem"
  unless th.type == mkConst goal do throwError "declaration target changed"
  let axioms ← collectAxioms name
  for a in axioms do
    unless [`propext, `Quot.sound, `Classical.choice].contains a do throwError "forbidden axiom {a}"
  event [("theorem",toJson name.toString),("goal",toJson goal.toString),
    ("dependencies",toJson (th.value.getUsedConstantsAsSet.toList.map Name.toString).mergeSort),
    ("axioms",toJson (axioms.map Name.toString))]

elab "#agent_goal " g:ident : command => liftTermElabM do
  let name ← realizeGlobalConstNoOverloadWithInfo g
  let .defnInfo decl ← getConstInfo name | throwError "expected a proposition definition"
  unless decl.type == mkSort .zero do throwError "goal must be a closed proposition"
  event [("goal",toJson name.toString),("statement",toJson (← ppExpr decl.value).pretty)]
