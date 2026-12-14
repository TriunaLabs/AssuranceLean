import AssuranceLean.Language

set_option warningAsError true
namespace Assurance

/-- One revision whose predicate can be applied to any candidate and scenario. -/
structure RequirementRule (Impl Input : Type) where
  id : String
  revision : String
  description : String
  holds : Impl → Input → Prop

structure RequirementSet (Impl Input : Type) where
  id : String
  revision : String
  members : List (RequirementRule Impl Input)
  nonempty : members ≠ []
  uniqueIds : (members.map RequirementRule.id).Nodup

namespace RequirementSet
variable {I X : Type} (s : RequirementSet I X)
def HoldsAt (f : I) (x : X) := ∀ r ∈ s.members, r.holds f x
def Meets (f : I) := ∀ x, s.HoldsAt f x
def Feasible := ∃ f, s.Meets f
def Conflict := ¬ s.Feasible
def MinimalConflict := s.Conflict ∧ ∀ omitted ∈ s.members,
  ∃ f : I, ∀ x, ∀ r ∈ s.members, r.id ≠ omitted.id → r.holds f x

/-- Member revisions added, removed or changed, keyed by the stable requirement ID. -/
def changes (next : RequirementSet I X) : List String := Id.run do
  let mut result := []
  for old in s.members do
    match next.members.find? (·.id == old.id) with
    | none => result := result ++ [s!"removed {old.id}@{old.revision}"]
    | some newRule =>
      if old.revision != newRule.revision then
        result := result ++ [s!"changed {old.id}@{old.revision} → {newRule.id}@{newRule.revision}"]
  for r in next.members do
    unless s.members.any (·.id == r.id) do
      result := result ++ [s!"added {r.id}@{r.revision}"]
  return result
end RequirementSet

structure RequirementAssessment {I X : Type} (s : RequirementSet I X) where
  implementation : I
  scenario : X
  applies : X → Prop
  succeeds : I → X → Prop

namespace RequirementAssessment
variable {I X : Type} {s : RequirementSet I X} (a : RequirementAssessment s)
def Meets := s.Meets a.implementation
def Fails := ¬ a.Meets
def Applicable := a.applies a.scenario
def Progress := ∀ x, a.applies x → a.succeeds a.implementation x
def ConflictAt := ¬ ∃ f, s.HoldsAt f a.scenario
/-- The selected rules belong to this revision and cannot hold together at this input. -/
def ConflictCore (rules : List (RequirementRule I X)) :=
  rules ⊆ s.members ∧ ¬ ∃ f : I, ∀ r ∈ rules, r.holds f a.scenario

theorem conflictAt_of_core {rules} (h : a.ConflictCore rules) : a.ConflictAt :=
  fun ⟨f, hf⟩ => h.2 ⟨f, fun r hr => hf r (h.1 hr)⟩
theorem conflict_of_case (h : a.ConflictAt) : s.Conflict :=
  fun ⟨f, hf⟩ => h ⟨f, hf a.scenario⟩
theorem feasible_of_meets (h : a.Meets) : s.Feasible := ⟨a.implementation, h⟩
theorem fails_of_conflict (h : s.Conflict) : a.Fails := fun hf => h (a.feasible_of_meets hf)
theorem progress_witness (applicable : a.Applicable) (progress : a.Progress) :
    a.succeeds a.implementation a.scenario := progress a.scenario applicable
end RequirementAssessment
end Assurance

open Lean Elab Command Meta
namespace Assurance.Language

private def checkText (fields : List (TSyntax `str)) : CommandElabM Unit := do
  for field in fields do
    if field.getString.trimAscii.isEmpty then throwErrorAt field "expected nonempty requirement text"

elab "assurance_requirement " n:ident " for " impl:term:max " on " input:term:max " where "
    &"id" " := " id:str &"revision" " := " rev:str &"description" " := " desc:str
    &"statement" " := " claim:term : command => do
  checkText [id, rev, desc]
  elabCommand (← `(def $n : Assurance.RequirementRule $impl $input := ⟨$id, $rev, $desc, $claim⟩))
  recordCoverage n .rule

private def obligations (n : Ident) (family : Name) (fields : List Name) : CommandElabM Unit := do
  for field in fields do
    let goal := mkIdentFrom n (n.getId ++ field)
    let projection := mkCIdent (family ++ field)
    elabCommand (← `(def $goal : Prop := $projection $n))

elab "assurance_requirement_set " n:ident " for " impl:term:max " on " input:term:max " where "
    &"id" " := " id:str &"revision" " := " rev:str &"members" " := " "[" rs:ident,+ "]" : command => do
  checkText [id, rev]
  elabCommand (← `(def $n : Assurance.RequirementSet $impl $input :=
    ⟨$id, $rev, [$rs,*], by decide, by decide⟩))
  obligations n `Assurance.RequirementSet [`Feasible, `Conflict, `MinimalConflict]
  recordCoverage n .bundle

elab "assurance_assessment " n:ident " of " bundle:ident " using " candidate:term:max " where "
    &"scenario" " := " x:withPosition(term) &"applies" " := " applies:withPosition(term)
    &"succeeds" " := " succeeds:term : command => do
  elabCommand (← `(def $n : Assurance.RequirementAssessment $bundle :=
    ⟨$candidate, $x, $applies, $succeeds⟩))
  obligations n `Assurance.RequirementAssessment [`Meets, `Fails, `Applicable, `Progress, `ConflictAt]
  recordCoverage n .assessment

def evidence (obj : Expr) (family field : Name) : MetaM (Option Name) := do
  let goal := obj.constName! ++ field
  let proofName := goal ++ `checked
  unless (← getEnv).contains proofName do return none
  auditNamedProof proofName goal
  unless ← isDefEq (mkConst goal) (← mkAppM (family ++ field) #[obj]) do
    throwError "{goal} differs from the assessment obligation"
  return some proofName

private def conclusion (choices : List (String × Option Name)) : String := Id.run do
  for (label, proof?) in choices do
    if let some p := proof? then return s!"{label} by {p}"
  return "UNRESOLVED"

def literalField (projection : Name) (obj : Expr) : MetaM String := do
  let some value := getStringValue? (← whnf (← mkAppM projection #[obj]))
    | throwError "expected literal revision metadata"
  return value

elab "#assurance_review " target:ident : command => liftTermElabM do
  let n ← realizeGlobalConstNoOverloadWithInfo target
  let a ← mkConstWithFreshMVarLevels n
  let_expr Assurance.RequirementAssessment _ _ set ← (← inferType a)
    | throwErrorAt target "expected a named requirement assessment"
  unless set.isConst do throwErrorAt target "expected a named requirement set"
  let id ← literalField ``Assurance.RequirementSet.id set
  let rev ← literalField ``Assurance.RequirementSet.revision set
  let some rules ← getListLit? (← whnf (← mkAppM ``Assurance.RequirementSet.members #[set]))
    | throwError "expected a list of requirement members"
  let members ← rules.mapM fun rule => do
    let i ← literalField ``Assurance.RequirementRule.id rule
    let v ← literalField ``Assurance.RequirementRule.revision rule
    return s!"{i}@{v}"
  let onSet := evidence set ``Assurance.RequirementSet
  let onAssessment := evidence a ``Assurance.RequirementAssessment
  let minimal ← onSet `MinimalConflict
  let conflict ← onSet `Conflict
  let localConflict ← onAssessment `ConflictAt
  let meets ← onAssessment `Meets
  let feasible ← onSet `Feasible
  let setStatus := conclusion [("MINIMAL CONFLICT", minimal), ("CONFLICT", conflict),
    ("CONFLICT", localConflict), ("FEASIBLE", feasible), ("FEASIBLE", meets)]
  let candidateStatus := conclusion [("FAILS", ← onAssessment `Fails), ("MEETS", meets),
    ("FAILS", minimal), ("FAILS", conflict), ("FAILS", localConflict)]
  let scenario ← whnf (← mkAppM ``Assurance.RequirementAssessment.scenario #[a])
  let caseStatus := conclusion [("CONFLICT", localConflict), ("SATISFIABLE", feasible),
    ("SATISFIABLE", meets)]
  let applicable ← onAssessment `Applicable
  let progress ← onAssessment `Progress
  let witness := if applicable.isSome && progress.isSome then "ESTABLISHED" else "UNRESOLVED"
  logInfo <| String.intercalate "\n" [
    s!"{id}@{rev} [{String.intercalate ", " members.toList}]",
    s!"Set: {setStatus}",
    s!"Implementation assessment {n}: {candidateStatus}",
    s!"Scenario {← ppExpr scenario}: {caseStatus}",
    s!"Applicability: {conclusion [("CHECKED", applicable)]}",
    s!"Conditional progress: {conclusion [("CHECKED", progress)]}",
    s!"Progress at this applicable scenario: {witness}"]

private def coreObligation (assessment bundle : Ident) (members : Array Ident) :
    CommandElabM (Term × Term) := do
  let goal ← `(Assurance.RequirementAssessment.ConflictCore $assessment [$members,*])
  let setDef ← `(Lean.Parser.Tactic.simpLemma| $bundle:ident)
  let defs ← (#[assessment] ++ members).mapM fun name =>
    `(Lean.Parser.Tactic.simpLemma| $name:ident)
  let tacticTerm ← `(set_option linter.unusedSimpArgs false in by
    constructor
    · simp [List.cons_subset, $setDef:simpLemma]
    · rintro ⟨candidate, facts⟩
      simp [$defs:simpLemma,*] at facts <;> omega)
  return (goal, tacticTerm)

/-- Probe without retaining trial declarations, errors or unfinished proof terms. -/
private def provesCore (goal tacticTerm : Term) : CommandElabM Bool := liftTermElabM do
  withoutModifyingState do
    try
      Term.withoutErrToSorry do
        let type ← Term.elabType goal
        let term ← Term.elabTermEnsuringType tacticTerm type
        Term.synthesizeSyntheticMVarsNoPostponing
        let term ← instantiateMVars term
        return !term.hasMVar && !term.hasSorry
    catch ex =>
      if ex.isInterrupt then throw ex
      return false

/-- Try the declared scenario, then remove each member whose omission still yields a proof. -/
elab "assurance_find_conflict " cert:ident " for " target:ident : command => do
  let (bundle, allRules, scenario) ← liftTermElabM do
    let a ← mkConstWithFreshMVarLevels (← realizeGlobalConstNoOverloadWithInfo target)
    let_expr Assurance.RequirementAssessment _ _ set ← (← inferType a)
      | throwErrorAt target "expected a named requirement assessment"
    let some bundle := set.constName? | throwErrorAt target "expected a named requirement set"
    let some rules ← getListLit? (← whnf (← mkAppM ``Assurance.RequirementSet.members #[set]))
      | throwErrorAt target "expected a list of named requirement members"
    let names ← rules.mapM fun rule => do
      let some name := rule.constName? | throwErrorAt target "expected a named requirement member"
      return name
    let scenario ← whnf (← mkAppM ``Assurance.RequirementAssessment.scenario #[a])
    return (mkCIdent bundle, names, toString (← ppExpr scenario))
  let probe := fun names => do
    let (goal, tacticTerm) ← coreObligation target bundle (names.map mkCIdent)
    provesCore goal tacticTerm
  unless ← probe allRules do
    logInfo m!"{target} at {scenario}: UNRESOLVED (no conflict proof found)"
    return
  let mut core := allRules
  for name in allRules do
    if core.size == 1 then break
    let reduced := core.filter (· != name)
    if ← probe reduced then core := reduced
  let (goal, tacticTerm) ← coreObligation target bundle (core.map mkCIdent)
  let checked := mkIdentFrom cert (cert.getId ++ `checked)
  elabCommand (← `(def $cert : Prop := $goal))
  elabCommand (← `(theorem $checked : $cert := $tacticTerm))
  liftTermElabM do
    auditNamedProof (← realizeGlobalConstNoOverloadWithInfo checked)
      (← realizeGlobalConstNoOverloadWithInfo cert)
  let labels ← liftTermElabM <| core.mapM fun name => do
    let id ← literalField ``Assurance.RequirementRule.id (mkConst name)
    let rev ← literalField ``Assurance.RequirementRule.revision (mkConst name)
    return s!"{id}@{rev}"
  logInfo m!"{target} at {scenario}: CONFLICT [{String.intercalate ", " labels.toList}] by {cert}.checked"

end Assurance.Language
