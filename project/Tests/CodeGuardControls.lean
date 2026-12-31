import AssuranceRuntime.CodeGuard
import AssuranceLean.Language
set_option warningAsError true
open AssuranceRuntime.CodeGuard

run_cmd
  Lean.Elab.Command.liftTermElabM do
    for n in [``AssuranceRuntime.CodeGuard.exact, ``mandatory, ``stale, ``blocked, ``withdraw,
              ``safe, ``no_duplicate, ``witness, ``repaired] do
      Assurance.Language.auditAxioms n

private def review (s : String) : Review :=
  ⟨s, s, true, ["integrity"], [⟨"integrity", s, .complete, true⟩], true, true, true, false, false, 10, 12⟩
#guard eligible (review "research")
#guard eligible (review "prior-use")
#guard !eligible {review "research" with reports := []}
#guard !eligible {review "prior-use" with counterexample := true}
#guard violation .omitAuthorization ⟨false, true, true, true, false⟩
#guard violation .omitObservation ⟨true, true, true, false, false⟩
