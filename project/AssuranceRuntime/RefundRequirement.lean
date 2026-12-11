import AssuranceLean.Language
import AssuranceRuntime.Refunds

set_option warningAsError true
namespace LanguageWalkthrough
open AssuranceRuntime.Refunds AssuranceRuntime.LLMContracts.Spending

assurance_requirement RefundLimitV1 where
  id := "REQ-PAY-014"
  revision := "1"
  description := "Total refunds against a capture never exceed its captured amount."
  statement := ∀ (captured : Nat) (requests : List Request),
    total (requests.foldl (post captured) []) ≤ captured

theorem refundLimitFromHistory : RefundLimitV1.statement := refund_cap_from_capture

end LanguageWalkthrough
