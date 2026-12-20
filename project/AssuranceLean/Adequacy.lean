import AssuranceLean.RequirementSets

set_option warningAsError true
namespace Assurance

/-- Requirements may quantify over a different input type than the observations.
For example a rule can quantify over an entire history, while a probe asks for one decision. -/
structure AdequacyStudy {I R : Type} (rules : RequirementSet I R) (X Y : Type) where
  admits : X → Prop
  observe : I → X → Y

namespace AdequacyStudy
variable {I R X Y : Type} {rules : RequirementSet I R} (s : AdequacyStudy rules X Y)

/-- A universal claim needs both a compliant implementation and an applicable input. -/
def Determined : Prop :=
  rules.Feasible ∧ (∃ x, s.admits x) ∧
    ∀ f g, rules.Meets f → rules.Meets g → ∀ x, s.admits x → s.observe f x = s.observe g x

abbrev Candidate (rules : RequirementSet I R) := { f : I // rules.Meets f }

structure Witness where
  left : Candidate rules
  right : Candidate rules
  input : { x // s.admits x }
  different : s.observe left.val input.val ≠ s.observe right.val input.val

def Gap := Nonempty s.Witness

theorem gap_excludes_determinacy (gap : s.Gap) : ¬ s.Determined := by
  obtain ⟨w⟩ := gap
  exact fun h => w.different (h.2.2 _ _ w.left.property w.right.property _ w.input.property)

/-- A useful proof rule when a domain already has a verified reference implementation. -/
theorem of_reference (ref : Candidate rules) (input : { x // s.admits x })
    (agrees : ∀ f, rules.Meets f → ∀ x, s.admits x → s.observe f x = s.observe ref.val x) :
    s.Determined :=
  ⟨⟨ref.val, ref.property⟩, ⟨input.val, input.property⟩, fun f g hf hg x hx =>
    (agrees f hf x hx).trans (agrees g hg x hx).symm⟩

/-- A domain controls the order of probes and candidate proposals. Both carry their obligations. -/
structure Trial where
  reference : Candidate rules
  alternatives : List (Candidate rules)
  probes : List { x // s.admits x }

namespace Trial
variable {s} (t : s.Trial)

/-- The first applicable disagreement, found in probe order, with both proofs attached. -/
def findGap [DecidableEq Y] : Option s.Witness :=
  t.probes.findSome? fun x =>
    t.alternatives.findSome? fun other =>
      if h : s.observe t.reference.val x.val = s.observe other.val x.val then none
      else some ⟨t.reference, other, x, h⟩

theorem gap_of_found [DecidableEq Y] (h : t.findGap.isSome = true) : s.Gap :=
  ⟨t.findGap.get h⟩

/-- Only the named sample and comparison family are covered. -/
def BoundedAgreement : Prop :=
  t.probes ≠ [] ∧ t.alternatives ≠ [] ∧
    ∀ x ∈ t.probes, ∀ g ∈ t.alternatives, s.observe t.reference.val x.val = s.observe g.val x.val

theorem bounded_of_search [DecidableEq Y] (inputs : t.probes.isEmpty = false)
    (others : t.alternatives.isEmpty = false) (checked : t.findGap.isSome = false) :
    t.BoundedAgreement := by
  refine ⟨fun h => ?_, fun h => ?_, ?_⟩
  · simp [h] at inputs
  · simp [h] at others
  intro x hx g hg
  have missing : t.findGap = none := by
    cases h : t.findGap with
    | none => rfl
    | some w => simp [h] at checked
  unfold findGap at missing
  have atX := List.findSome?_eq_none_iff.mp missing x hx
  have atG := List.findSome?_eq_none_iff.mp atX g hg
  by_cases same : s.observe t.reference.val x.val = s.observe g.val x.val
  · exact same
  · simp [same] at atG

/-- Lifting a finite result requires covering *every* admitted input and compliant implementation. -/
theorem determined_of_coverage (bounded : t.BoundedAgreement)
    (allInputs : ∀ x, x ∈ t.probes)
    (allModels : ∀ f, f = t.reference ∨ f ∈ t.alternatives) : s.Determined := by
  obtain ⟨probe, _⟩ := List.exists_mem_of_ne_nil _ bounded.1
  apply s.of_reference t.reference probe
  intro f meets x hx
  rcases allModels ⟨f, meets⟩ with eq | mem
  · exact congrArg (fun m : Candidate rules => s.observe m.val x) eq
  · exact (bounded.2.2 ⟨x,hx⟩ (allInputs _) _ mem).symm

def summary [DecidableEq Y] [Repr X] [Repr Y] : String :=
  match t.findGap with
  | some w =>
    let x := w.input.val
    s!"Witness {reprStr x}, observed {reprStr (s.observe w.left.val x)} vs {reprStr (s.observe w.right.val x)}"
  | none =>
    if t.probes.isEmpty || t.alternatives.isEmpty then "UNRESOLVED (empty search)"
    else s!"BOUNDED AGREEMENT (probes {t.probes.length}, alternatives {t.alternatives.length})"
end Trial

/-- Enumerate finite models using a decidable *whole contract*. For infinite rules
provide proof-carrying alternatives directly or have an adapter discharge the proofs. -/
def candidates (bundle : RequirementSet I R) (proposals : List I)
    (check : ∀ f, Decidable (bundle.Meets f)) : List (Candidate bundle) :=
  proposals.filterMap fun f => match check f with
    | .isTrue h => some ⟨f, h⟩
    | .isFalse _ => none

/-- Compute each implementation's state separately before observing the final event. -/
def afterHistory {State Event : Type} (initial : State)
    (step : I → State → Event → State) (inspect : I → State → Event → Y)
    (f : I) (history : List Event × Event) : Y :=
  inspect f (history.1.foldl (step f) initial) history.2

end AdequacyStudy
end Assurance

open Lean Elab Command Meta
namespace Assurance.Language

elab "assurance_adequacy " n:ident " of " bundle:ident " on " x:term:max
    &"observing" y:term:max " where "
    &"admits" " := " domain:withPosition(term) &"observe" " := " obs:term : command => do
  elabCommand (← `(def $n : Assurance.AdequacyStudy $bundle $x $y := ⟨$domain, $obs⟩))
  let gap := mkIdentFrom n (n.getId ++ `Gap)
  let det := mkIdentFrom n (n.getId ++ `Determined)
  elabCommand (← `(def $gap : Prop := Assurance.AdequacyStudy.Gap $n))
  elabCommand (← `(def $det : Prop := Assurance.AdequacyStudy.Determined $n))

private def reportAdequacy (target : Ident) (trial : Option Ident) : CommandElabM Unit := do
  let status ← liftTermElabM do
    let n ← realizeGlobalConstNoOverloadWithInfo target
    let study := mkConst n
    let_expr Assurance.AdequacyStudy _ _ rules _ _ ← (← inferType study)
      | throwErrorAt target "expected an adequacy study"
    auditAxioms n
    let id ← literalField ``Assurance.RequirementSet.id rules
    let rev ← literalField ``Assurance.RequirementSet.revision rules
    let gap ← evidence study ``Assurance.AdequacyStudy `Gap
    let det ← evidence study ``Assurance.AdequacyStudy `Determined
    if let some t := trial then
      let plan ← realizeGlobalConstNoOverloadWithInfo t
      unless ← isDefEq (← inferType (mkConst plan)) (← mkAppM ``Assurance.AdequacyStudy.Trial #[study]) do
        throwErrorAt t "trial belongs to a different adequacy study"
      auditAxioms plan
    let verdict := match gap, det with
      | some p, _ => s!"CHECKED DISAGREEMENT by {p}"
      | _, some p => s!"PROVED AGREEMENT by {p}"
      | _, _ => if trial.isSome then "SEARCH" else "UNRESOLVED"
    return s!"{id}@{rev} / {n} — {verdict}"
  logInfo status
  if let some t := trial then
    elabCommand (← `(#eval Assurance.AdequacyStudy.Trial.summary $t))

elab "#assurance_adequacy " target:ident : command => reportAdequacy target none
elab "#assurance_adequacy " target:ident &"search" trial:ident : command =>
  reportAdequacy target (some trial)

end Assurance.Language
