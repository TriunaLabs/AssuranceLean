import AssuranceLean.LanguageModel
import AssuranceLean.ExternalPremise
import Lean.Util.CollectAxioms

set_option warningAsError true
open Lean Elab Command Meta
namespace Assurance.Language

/-- Persist declaration identities across module imports. Proof status is read at inspection time. -/
inductive CoverageEntry where
  | requirement (name : Name)
  | rule (name : Name)
  | bundle (name : Name)
  | assessment (name : Name)
  | contract (name family : Name)
  | trace (name model requirement : Name)

initialize coverageEntries : SimplePersistentEnvExtension CoverageEntry (Array CoverageEntry) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun entries => entries.flatten
    addEntryFn := Array.push
  }

def recordCoverage (decl : Ident) (entry : Name → CoverageEntry) : CommandElabM Unit := do
  let name ← liftTermElabM <| realizeGlobalConstNoOverloadWithInfo decl
  modifyEnv (coverageEntries.addEntry · (entry name))

private def child (id : Ident) (suffix : Name) : Ident :=
  mkIdentFrom id (id.getId ++ suffix)

private def applyArgs (fn : Term) (args : Array Ident) : CommandElabM Term := do
  if args.isEmpty then return fn
  `($fn $args*)

private def quantify (xs : Array Ident) (types : Array Term) (body : Term) : CommandElabM Term := do
  let mut result := body
  for (x, ty) in (xs.zip types).reverse do
    result ← `(∀ ($x : $ty), $result)
  return result

/-- Generate named, closed obligations and a theorem deriving the declared claim from them. -/
private def declareCase (n : Ident) (xs : Array Ident) (types : Array Term)
    (modelType modelValue : Term) (host : TSyntax `str) (family : Name)
    (first second conclusion : Name) : CommandElabM Unit := do
  elabCommand (← `(def $n $[($xs : $types)]* : $modelType := $modelValue))
  let spec ← applyArgs n xs
  for field in [first, second, conclusion] do
    let projection := mkCIdent (family ++ field)
    let prop ← quantify xs types (← `($projection $spec))
    let id := child n field
    elabCommand (← `(def $id : Prop := $prop))
  let goalA := child n first
  let goalB := child n second
  let goalC := child n conclusion
  let derivation := child n `derive
  let law := mkCIdent (family ++ `derive)
  let ha ← `(ident| hFirst)
  let hb ← `(ident| hSecond)
  let a ← applyArgs ha xs
  let b ← applyArgs hb xs
  let mut body ← `($law $spec $a $b)
  for x in xs.reverse do body ← `(fun $x => $body)
  elabCommand (← `(theorem $derivation ($ha : $goalA) ($hb : $goalB) : $goalC := $body))
  let premise := child n `hostPremise
  elabCommand (← `(def $premise : String := $host))
  recordCoverage n (.contract · family)

private def parameters (bs : Array (TSyntax `Lean.Parser.Term.bracketedBinder)) :
    CommandElabM (Array Ident × Array Term) := do
  let pairs ← bs.mapM fun b => do
    match b with
    | `(bracketedBinder| ($x:ident : $ty:term)) => pure (x, ty)
    | _ => throwErrorAt b "expected an explicit parameter (name : type)"
  return pairs.unzip

elab "assurance_workflow " n:ident bs:bracketedBinder* " where "
    &"state" " := " s:withPosition(term) &"request" " := " a:withPosition(term) &"initial" " := " i:withPosition(term)
    &"transition" " := " t:withPosition(term) &"invariant" " := " p:withPosition(term) &"host" " := " h:str : command => do
  let (xs, types) ← parameters bs
  declareCase n xs types (← `(Assurance.Workflow $s $a)) (← `(⟨$i, $t, $p⟩)) h
    `Assurance.Workflow `Initial `Preserves `Safe

elab "assurance_evidence " n:ident bs:bracketedBinder* " where "
    &"input" " := " i:withPosition(term) &"expected_type" " := " e:withPosition(term) &"observed_type" " := " o:withPosition(term)
    &"expected" " := " getE:withPosition(term) &"observed" " := " getO:withPosition(term) &"classify" " := " judge:withPosition(term)
    &"match_rule" " := " m:withPosition(term) &"conflicts" " := " c:withPosition(term) &"host" " := " h:str : command => do
  let (xs, types) ← parameters bs
  declareCase n xs types (← `(Assurance.Observation $i $e $o))
    (← `(⟨$getE, $getO, $judge, $m, $c⟩)) h `Assurance.Observation `MatchRule `ConflictRule `Complete

elab "assurance_effects " n:ident bs:bracketedBinder* " where "
    &"input" " := " i:withPosition(term) &"output" " := " o:withPosition(term) &"effect" " := " e:withPosition(term)
    &"requires" pre:withPosition(term) &"ensures" post:withPosition(term) &"permits" allow:withPosition(term)
    " using " run:withPosition(term) &"host" " := " h:str : command => do
  let (xs, types) ← parameters bs
  declareCase n xs types (← `(Assurance.EffectProgram $i $o $e))
    (← `(⟨⟨$pre, $post, $allow⟩, $run⟩)) h `Assurance.EffectProgram `Guarantee `Allowed `Certified

private def rootId (name : Name) := mkIdent (`_root_ ++ name)

elab "assurance_requirement " n:ident " where " &"id" " := " id:str
    &"revision" " := " rev:str &"description" " := " desc:str
    &"statement" " := " claim:term : command => do
  for field in [id, rev, desc] do
    if field.getString.trimAscii.isEmpty then throwErrorAt field "expected nonempty requirement text"
  elabCommand (← `(def $n : Assurance.Requirement := ⟨$id, $rev, $desc, $claim⟩))
  recordCoverage n .requirement

def auditAxioms (proofName : Name) : MetaM Unit := do
  let axioms ← collectAxioms proofName
  for a in axioms do
    unless [`propext, `Quot.sound, `Classical.choice].contains a do
      throwError "{proofName} depends on disallowed axiom {a}"

elab "assurance_premise " n:ident " where " &"scope" " := " s:withPosition(term)
    &"evidence" " := " e:withPosition(term) &"tenant" " := " tenant:withPosition(term)
    &"supports" " := " supports:term : command => do
  let label := quote ((← getCurrNamespace) ++ n.getId).toString
  elabCommand (← `(def $n : Assurance.ExternalPremise $s $e := ⟨$label, $tenant, $supports⟩))

elab "assurance_dependency " n:ident " on " premise:ident " using " thm:ident : command => do
  let t ← liftTermElabM <| realizeGlobalConstNoOverloadWithInfo thm
  let .thmInfo _ ← getConstInfo t | throwErrorAt thm "expected a checked theorem"
  liftTermElabM <| auditAxioms t
  let label := quote t.toString
  elabCommand (← `(def $n := Assurance.PremiseDependency.mk $premise $label $thm))
  liftTermElabM do auditAxioms (← realizeGlobalConstNoOverloadWithInfo n)

/-- Require a theorem of the exact named proposition with the project's standard axiom budget. -/
def auditNamedProof (proofName goal : Name) : MetaM Unit := do
  let .thmInfo info ← getConstInfo proofName | throwError "{proofName} must be a theorem"
  unless info.type == mkConst goal do throwError "{proofName} must prove {goal}"
  auditAxioms proofName

elab "assurance_discharge " target:ident " proof " p:term : command => do
  let goal ← liftTermElabM <| realizeGlobalConstNoOverloadWithInfo target
  let name := goal ++ `checked
  elabCommand (← `(theorem $(rootId name) : $target := $p))
  liftTermElabM <| auditNamedProof name goal

/-- Read the actual premises and conclusion from the generated derivation's type. -/
def goals (n : Name) : MetaM (Name × Name × Name) := do
  let info ← getConstInfo (n ++ `derive)
  forallTelescope info.type fun args result => do
    let #[a,b] := args | throwError "{n} requires a two-premise assurance derivation"
    return (← (← inferType a).constName?.getDM (throwError "expected a named obligation"),
      ← (← inferType b).constName?.getDM (throwError "expected a named obligation"),
      ← result.constName?.getDM (throwError "expected a named guarantee"))

elab "assurance_establish " target:ident : command => do
  let n ← liftTermElabM <| realizeGlobalConstNoOverloadWithInfo target
  let (a,b,c) ← liftTermElabM <| goals n
  for obligation in [a,b] do
    unless (← getEnv).contains (obligation ++ `checked) do throwError "open obligation {obligation}"
    liftTermElabM <| auditNamedProof (obligation ++ `checked) obligation
  let name := n ++ `checked
  elabCommand (← `(theorem $(rootId name) : $(mkIdent c) :=
    $(mkIdent (n ++ `derive)) $(mkIdent (a ++ `checked)) $(mkIdent (b ++ `checked))))
  liftTermElabM <| auditNamedProof name c

/-- Link an established guarantee to the exact formal statement of a named requirement. -/
elab "assurance_trace " link:ident " from " model:ident " to " req:ident : command => do
  let n ← liftTermElabM <| realizeGlobalConstNoOverloadWithInfo model
  let (_, _, guarantee) ← liftTermElabM <| goals n
  let checked := n ++ `checked
  unless (← getEnv).contains checked do throwErrorAt model "contract {n} has no established theorem"
  let requirement ← liftTermElabM <| realizeGlobalConstNoOverloadWithInfo req
  liftTermElabM do
    auditNamedProof checked guarantee
    let claim ← mkAppM ``Assurance.Requirement.statement #[← mkConstWithFreshMVarLevels requirement]
    unless ← isDefEq (mkConst guarantee) claim do
      throwErrorAt req "requirement {requirement} differs from established guarantee {guarantee}"
  elabCommand (← `(theorem $link : Assurance.Requirement.statement $req := $(rootId checked)))
  liftTermElabM do auditAxioms (← realizeGlobalConstNoOverloadWithInfo link)
  recordCoverage link (.trace · n requirement)

private def explainStatement (model : Name) (statement : Expr) : MetaM Expr := do
  let families := [`Assurance.Workflow, `Assurance.Observation, `Assurance.EffectProgram,
    `Assurance.SkillContract]
  Meta.transform statement (pre := fun e => do
    if let some r ← reduceProjOf? e families.contains then return .visit r
    if let some r ← delta? e (fun f => f == model || families.contains f.getPrefix) then
      return .visit r
    if e.isHeadBetaTarget then return .visit e.headBeta
    if e.isProj then
      if let some r ← reduceProj? e then return .visit r
    return .continue) (post := fun e => return .done e.headBeta)

elab "#assurance_explain " target:ident : command => liftTermElabM do
  let n ← realizeGlobalConstNoOverloadWithInfo target
  let (a,b,c) ← goals n
  for (goal, proofName) in [(c, n ++ `checked), (a, a ++ `checked), (b, b ++ `checked)] do
    let info ← getConstInfo goal
    let some statement := info.value? | throwError "expected a proposition definition"
    let mut status := "OPEN"
    if (← getEnv).contains proofName then
      auditNamedProof proofName goal
      status := s!"CHECKED by {proofName}"
    logInfo m!"{goal}: {status}\n  {← ppExpr (← explainStatement n statement)}"
  let host ← getConstInfo (n ++ `hostPremise)
  logInfo m!"External host premise: {← ppExpr (host.value?.getD (mkStrLit ""))}"
end Assurance.Language
