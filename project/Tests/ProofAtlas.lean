import AssuranceLean.PaymentGuard
import AssuranceLean.Deployment
import AssuranceRuntime.ReportReview
import AssuranceRuntime.Refunds
import AssuranceRuntime.ArtifactObservation
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

open Lean Elab Command Meta
open AssuranceRuntime LLMContracts

/- Inspect references in the elaborated proof term. Only the selected theorems
    are drawn; axiom collection traverses the full dependency closure. -/
run_cmd
  liftTermElabM do
    let selected := #[
      ``ReportReview.dispatch_iff, ``Citations.accept_iff,
      ``Spending.book_iff, ``Handoffs.issue_iff,
      ``ReportReview.expired_never_opens, ``ReportReview.opened_iff,
      ``Spending.history_within, ``Spending.step_within,
      ``ArtifactObservation.indeterminate_iff, ``ArtifactObservation.matched_iff,
      ``ArtifactObservation.mismatch_iff,
      ``Assurance.Payment.Workflow.payment_guard,
      ``Assurance.Deployment.request_guard, ``Assurance.Deployment.accept_iff,
      ``AssuranceLib.accepted_guard, ``Refunds.refund_cap_from_capture,
      ``Refunds.refund_history_within, ``Refunds.refund_step_within, ``Refunds.refund_book_iff,
      ``Refunds.competing_refund_cannot_book]
    let mut rows := #[]
    for name in selected do
      let .thmInfo thm ← getConstInfo name | throwError "{name} must be a theorem"
      let refs := thm.value.getUsedConstantsAsSet
      let axioms ← collectAxioms name
      rows := rows.push <| Json.mkObj [
        ("name", toJson name.toString),
        ("type", toJson (← ppExpr thm.type).pretty),
        ("uses", toJson ((selected.filter refs.contains).map Name.toString)),
        ("axioms", toJson ((axioms.toList.map Name.toString).mergeSort))]
    IO.println (Json.mkObj [("lean", toJson Lean.versionString), ("theorems", Json.arr rows)]).compress
