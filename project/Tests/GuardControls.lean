import AssuranceRuntime.GuardedReview
import AssuranceLean.Language

set_option warningAsError true
open AssuranceRuntime.Guarded

run_cmd
  Lean.Elab.Command.liftTermElabM do
    for n in [``all_gates, ``exact_admission, ``dispatch_iff, ``no_charge, ``exact_debit,
              ``uncertain, ``no_retry, ``at_most_once, ``terminal, ``history_once, ``child, ``transitive] do
      Assurance.Language.auditAxioms n

#guard reconcile .dispatched true false == .absent
#guard reconcile .dispatched true true == .observed
#guard reconcile .reserved true true == .reserved

private def exampleInput (profile claim recipient : String) : Check :=
  let b : Binding := ⟨profile, "worker", claim, "stage-review", "local-inbox", recipient,
                      "assemble-review", "digest", "op", "nonce"⟩
  let s : Stamp := ⟨"store", "head", 1, 0⟩
  ⟨b, b, s, s, "policy", "policy", ⟨10, 18⟩, 10,
   true, true, true, true, true, true, true, true, ⟨1, 100⟩, 100⟩

private def research := exampleInput "research" "conditional-statement-review@1" "research-review"
private def priorUse := exampleInput "prior-use" "counsel-packet-review@1" "counsel-review"

example : deliveries .proposed [research, research, research] = 1 := by decide
example : deliveries .proposed [priorUse, priorUse, priorUse] = 1 := by decide
example : deliveries .proposed [research, {research with now := 18}, research] = 0 := by decide
example : deliveries .proposed [priorUse, {priorUse with fresh := false}, priorUse] = 0 := by decide
