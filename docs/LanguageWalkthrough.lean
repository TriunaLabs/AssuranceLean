import AssuranceLean

set_option warningAsError true
namespace LanguageWalkthrough
open AssuranceRuntime AssuranceRuntime.Refunds AssuranceRuntime.LLMContracts.Spending

assurance_workflow RefundCap (captured : Nat) where
  state := List Reservation
  request := Request
  initial := []
  transition := post captured
  invariant := fun ledger => total ledger ≤ captured
  host := "Serialize the read, decision and posting for one immutable capture."

#assurance_explain RefundCap

assurance_discharge RefundCap.Initial proof (by intro captured; exact Nat.zero_le captured)
assurance_discharge RefundCap.Preserves proof (by
  intro captured ledger request within
  exact refund_step_within captured ledger request within)
assurance_establish RefundCap

example (cap : Nat) (requests : List Request) : total (requests.foldl (post cap) []) ≤ cap :=
  RefundCap.checked cap requests

open ArtifactObservation
-- Split the production observer's input into the two channels the judge may read.
abbrev Expected := Key × Option Binding
abbrev Observed := Option String × Option String

def classifyExport (expected : Expected) (observed : Observed) : Verdict :=
  evaluate ⟨expected.1, observed.1, expected.2, observed.2⟩

assurance_evidence ExportFile where
  input := Evidence
  expected_type := Expected
  observed_type := Observed
  expected := fun e => (e.requested, e.manifest)
  observed := fun e => (e.completion, e.readDigest)
  classify := classifyExport
  match_rule := Matches
  conflicts := Conflicts
  host := "Authenticate the expected job-to-file binding; obtain the consumer bytes independently."

assurance_discharge ExportFile.MatchRule proof matched_iff
assurance_discharge ExportFile.ConflictRule proof mismatch_iff
assurance_establish ExportFile

example (e : Evidence) : ExportFile.evaluate e = .indeterminate ↔ ¬ Matches e ∧ ¬ Conflicts e :=
  (ExportFile.checked e).2.2

#assurance_explain RefundCap
#assurance_explain ExportFile
end LanguageWalkthrough
