import AssuranceLean
set_option warningAsError true

namespace LanguageControls

assurance_workflow Keep (T : Type) (seed : T) where
  state := T
  request := Unit
  initial := seed
  transition := fun value _ => value
  invariant := fun value => value = seed
  host := "The observed transition leaves this value unchanged."

assurance_discharge Keep.Initial proof (by intro T seed; rfl)
assurance_discharge Keep.Preserves proof (by intro T seed s _ h; exact h)
assurance_establish Keep

assurance_requirement KeepV1 where
  id := "REQ-KEEP"
  revision := "1"
  description := "Every finite history preserves the initial value."
  statement := ∀ (T : Type) (seed : T) (actions : List Unit),
    actions.foldl (fun value _ => value) seed = seed

assurance_trace keepProof from Keep to KeepV1
example : KeepV1.statement := keepProof

axiom unreviewedText : String
noncomputable def Unreviewed : Assurance.Requirement := { KeepV1 with description := unreviewedText }

/-- error: LanguageControls.unreviewedProof depends on disallowed axiom LanguageControls.unreviewedText -/
#guard_msgs in
assurance_trace unreviewedProof from Keep to Unreviewed

assurance_requirement KeepV2 where
  id := "REQ-KEEP"
  revision := "2"
  description := "Every history contains at least one request."
  statement := ∀ actions : List Unit, 0 < actions.length

/-- error: requirement LanguageControls.KeepV2 differs from established guarantee LanguageControls.Keep.Safe -/
#guard_msgs in
assurance_trace staleLink from Keep to KeepV2

/-- error: expected nonempty requirement text -/
#guard_msgs in
assurance_requirement EmptyRevision where
  id := "REQ-KEEP"
  revision := " "
  description := "Missing revision."
  statement := True
example : ([()].foldl (Keep Nat 3).transition 3) = 3 := Keep.checked Nat 3 [()]

assurance_workflow Over (cap : Nat) where
  state := Nat
  request := Nat
  initial := 0
  transition := fun balance amount => balance + amount
  invariant := fun balance => balance ≤ cap
  host := "One capture."

assurance_discharge Over.Initial proof Nat.zero_le

/-- error: contract LanguageControls.Over has no established theorem -/
#guard_msgs in
assurance_trace openLink from Over to KeepV1

-- An initially valid capture of zero is violated by the very first request.
example : ¬ Over.Preserves := fun keep => Nat.not_succ_le_zero 0 (keep 0 0 1 (Nat.zero_le 0))

/-- error: open obligation LanguageControls.Over.Preserves -/
#guard_msgs in
assurance_establish Over

axiom pretendSafe : Over.Preserves
/-- error: LanguageControls.Over.Preserves.checked depends on disallowed axiom LanguageControls.pretendSafe -/
#guard_msgs in
assurance_discharge Over.Preserves proof pretendSafe

assurance_evidence AlwaysMatched where
  input := Option Nat
  expected_type := Nat
  observed_type := Option Nat
  expected := fun _ => 17
  observed := id
  classify := fun _ _ => .matched
  match_rule := fun obs => obs = some 17
  conflicts := fun obs => ∃ n, obs = some n ∧ n ≠ 17
  host := "Observe the consumer response."

example : ¬ AlwaysMatched.MatchRule := by
  intro h
  have impossible : (none : Option Nat) = some 17 := (h none).mp rfl
  contradiction

inductive Tool where | draft | send
  deriving DecidableEq
assurance_effects ExtraSend where
  input := Unit
  output := Unit
  effect := Tool
  requires fun _ => True
  ensures fun _ _ => True
  permits fun _ e => e = .draft
  using fun _ => ((), [.draft, .send])
  host := "All sends go through the tool host."

assurance_discharge ExtraSend.Guarantee proof (by intro _ _; trivial)
example : ¬ ExtraSend.Allowed := by
  intro h
  have impossible : Tool.send = Tool.draft := h () trivial .send (by decide)
  contradiction

-- A formally correct classifier can compare two copies of the same observation.
-- The host's statement of independence does not authenticate either source.
assurance_evidence Circular where
  input := Nat
  expected_type := Nat
  observed_type := Nat
  expected := id
  observed := id
  classify := fun expected observed => if expected = observed then .matched else .mismatch
  match_rule := fun n => n = n
  conflicts := fun n => n ≠ n
  host := "The producer and consumer observations should be independent."

assurance_discharge Circular.MatchRule proof (by intro n; change (_ = _ ↔ n = n); simp [Assurance.Observation.evaluate, Circular])
assurance_discharge Circular.ConflictRule proof (by intro n; simp [Assurance.Observation.evaluate, Circular])
assurance_establish Circular
example : Circular.evaluate 999 = .matched := rfl

open AssuranceRuntime.OperationalPremises

-- Evidence for the refund writer cannot inhabit the export observer's evidence type.
example (_writer : Assurance.PremiseEvidence RefundSubject WriterObservation) :
    Option (Assurance.PremiseEvidence AssuranceRuntime.ExportProvenance.Subject ReadObservation) := by
  fail_if_success exact some _writer
  exact none

/-- error: expected a checked theorem -/
#guard_msgs in
assurance_dependency UncheckedPremiseLink on SerializedWriter using pretendSafe

end LanguageControls
