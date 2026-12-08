import AssuranceRuntime.ReportReview
open AssuranceRuntime.LLMContracts AssuranceRuntime.ReportReview

namespace ReviewerControls
private def grant : Handoffs.Grant := ⟨"reviewer", "team-a", "report", [.read], 4, 8⟩

example : decideOpen grant "reviewer" "team-a" "report" 4 false = .opened := rfl
example : decideOpen grant "reviewer" "team-a" "report" 7 false = .opened := rfl
example : decideOpen grant "reviewer" "team-a" "report" 8 false = .expired := rfl
example : decideOpen grant "reviewer" "team-a" "report" 7 true = .revoked := rfl
example : decideOpen grant "reviewer" "team-a" "report" 3 false = .tooEarly := rfl
example : decideOpen grant "author" "team-a" "report" 7 false = .wrongHolder := rfl
example : decideOpen grant "reviewer" "team-b" "report" 7 false = .wrongScope := rfl
example : decideOpen grant "reviewer" "team-a" "other" 7 false = .wrongScope := rfl
example : decideOpen { grant with actions := [.write] } "reviewer" "team-a" "report" 7 false
    = .missingRead := rfl

#print axioms opened_iff
#print axioms revoked_denies
#print axioms expired_never_opens
end ReviewerControls
