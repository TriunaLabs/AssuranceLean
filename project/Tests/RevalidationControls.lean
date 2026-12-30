import AssuranceLean.AutomaticRevalidation
import AssuranceLean.Arguments
import AssuranceLean.Adequacy

set_option warningAsError true
open Assurance Assurance.Revalidation
namespace RevalidationControls

run_cmd
  Lean.Elab.Command.liftTermElabM do
    for name in [``Arguments.fires_iff, ``Arguments.supported_iff_route, ``Arguments.alternative,
                 ``Arguments.veto, ``Arguments.review_needs_all, ``Arguments.finite_derivation,
                 ``Arguments.seedless, ``Arguments.ready_grounded] do
      Assurance.Language.auditAxioms name

run_cmd
  Lean.Elab.Command.liftTermElabM do
    for name in [``visible_iff, ``supported_iff, ``challenge_precedence, ``retirement_blocks, ``ready_iff,
                 ``later_preserves_history, ``unrelated_preserves, ``stable_between, ``ready_stable_between,
                 ``backup_rebinds, ``defeated_blocks_rebind, ``admitLocal_iff, ``rebind_fences] do
      Assurance.Language.auditAxioms name

#guard rebound [[.supported, .supported]] [[.expired, .supported]]
#guard !rebound [[.missing, .supported]] [[.expired, .supported]]
#guard !rebound [[.supported, .supported]] [[.conflicting, .supported]]
#guard !admitLocal 3 4 true true [[.supported]] [[.supported]]
#guard !admitLocal 4 4 true false [[.supported]] [[.supported]]
#guard admitLocal 4 4 true true [[.supported]] [[.supported]]

#guard !ready []
#guard !ready [[]]
#guard !ready [[.missing], [.supported]]
#guard !ready [[.supported, .conflicting]]
#guard ready [[.expired, .supported], [.supported, .superseded]]
#guard !ready [[.expired, .superseded]]

abbrev Groups := List (List Status)
abbrev Policy := Groups → Bool

assurance_requirement HasSupport for Policy on Groups where
  id := "evidence" revision := "1" description := "Every required group has positive support."
  statement := fun f rows => f rows = true →
    rows ≠ [] ∧ ∀ row ∈ rows, Status.supported ∈ row

assurance_requirement Progress for Policy on Groups where
  id := "progress" revision := "1" description := "Admit fully supported, uncontested evidence."
  statement := fun f rows => (rows ≠ [] ∧ ∀ row ∈ rows,
    Status.supported ∈ row ∧ Status.conflicting ∉ row) → f rows = true

assurance_requirement Veto for Policy on Groups where
  id := "counterevidence" revision := "1" description := "An active challenge blocks review readiness."
  statement := fun f rows => f rows = true → ∀ row ∈ rows, Status.conflicting ∉ row

assurance_requirement_set WithoutVeto for Policy on Groups where
  id := "support" revision := "1" members := [HasSupport, Progress]
assurance_requirement_set WithVeto for Policy on Groups where
  id := "support" revision := "2" members := [HasSupport, Progress, Veto]

theorem positive (rows : Groups) : HasSupport.holds ready rows := by
  intro h
  obtain ⟨ne, ok⟩ := (ready_iff rows).mp h
  exact ⟨ne, fun r mem => (ok r mem).1⟩

theorem progress (rows : Groups) : Progress.holds ready rows := (ready_iff rows).mpr

def original : AdequacyStudy.Candidate WithoutVeto :=
  ⟨ready, by
    intro rows rule h
    simp [WithoutVeto] at h
    rcases h with rfl | rfl
    · exact positive rows
    · exact progress rows⟩

def permissive : AdequacyStudy.Candidate WithoutVeto :=
  ⟨fun rows => !rows.isEmpty && rows.all (·.contains .supported), by
    intro rows rule h
    simp [WithoutVeto] at h
    rcases h with rfl | rfl
    · simp [HasSupport]
    · intro ok
      simp
      exact ⟨ok.1, fun r mem => (ok.2 r mem).1⟩⟩

assurance_adequacy Weak of WithoutVeto on Groups observing Bool where
  admits := fun _ => True
  observe := fun f rows => f rows

def trial : Weak.Trial where
  reference := original
  alternatives := [permissive]
  probes := [⟨[[.missing]], trivial⟩, ⟨[[.supported]], trivial⟩, ⟨[[.supported, .conflicting]], trivial⟩]

assurance_discharge Weak.Gap proof (trial.gap_of_found (by decide))
#assurance_adequacy Weak search trial

def strict : AdequacyStudy.Candidate WithVeto :=
  ⟨ready, by
    intro rows rule h
    simp [WithVeto] at h
    rcases h with rfl | rfl | rfl
    · exact positive rows
    · exact progress rows
    · intro supported row mem
      exact ((ready_iff rows).mp supported |>.2 row mem).2⟩

assurance_adequacy Complete of WithVeto on Groups observing Bool where
  admits := fun _ => True
  observe := fun f rows => f rows

assurance_discharge Complete.Determined proof (by
  apply Complete.of_reference strict ⟨[[.supported]], trivial⟩
  intro f meets rows _
  change f rows = ready rows
  apply Bool.eq_iff_iff.mpr
  rw [ready_iff]
  constructor
  · intro h
    have pos := meets rows HasSupport (by simp [WithVeto]) h
    have safe := meets rows Veto (by simp [WithVeto]) h
    exact ⟨pos.1, fun r mem => ⟨pos.2 r mem, safe r mem⟩⟩
  · exact meets rows Progress (by simp [WithVeto]))
#assurance_adequacy Complete

end RevalidationControls
