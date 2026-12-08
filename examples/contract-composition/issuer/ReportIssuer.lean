import AssuranceLib.Composition
import AssuranceRuntime.LLMContracts

set_option warningAsError true
namespace ReportIssuer
open Assurance AssuranceLib.Composition AssuranceRuntime.LLMContracts.Handoffs

inductive Need where | authenticatedParent deriving DecidableEq

structure Audit where
  authenticated : Bool

def authenticatedParent : ExternalPremise Grant Audit :=
  ⟨"AuthenticatedParent", Grant.tenant, Audit.authenticated⟩

structure Request where
  actor : String
  issuedAt : Nat
  parent : Grant
  child : Grant

/-- Give the reviewer only the proposed grant, after checking the issuer's delegation policy. -/
def stage : Stage Request (Grant × Nat) Need where
  required := [.authenticatedParent]
  run r := if issue r.actor r.issuedAt r.parent r.child then some (r.child, r.issuedAt) else none
  spec r delivery := delivery = (r.child, r.issuedAt) ∧ r.actor = r.parent.holder ∧ .delegate ∈ r.parent.actions ∧
    Active r.child r.issuedAt ∧ Within r.child r.parent
  correct := by
    intro r g
    rw [← issue_iff]
    split <;> rename_i h
    · simp [h, eq_comm]
    · simp [h]

end ReportIssuer
