import AssuranceLib.Composition
import AssuranceRuntime.ReportReview

set_option warningAsError true
namespace ReportReader
open Assurance AssuranceLib.Composition AssuranceRuntime.ReportReview AssuranceRuntime.LLMContracts.Handoffs

inductive Need where | revocationSnapshot deriving DecidableEq

structure Snapshot where
  revoked : Bool

/-- Either revocation value is evidence. The read gate denies an explicitly revoked grant. -/
def revocationSnapshot : ExternalPremise Grant Snapshot :=
  ⟨"RevocationSnapshot", Grant.tenant, fun _ => true⟩

structure Context where
  reviewer : String
  tenant : String
  resource : String
  openedAt : Nat
  snapshot : Option (PremiseEvidence Grant Snapshot)

def Context.revoked (c : Context) : Bool :=
  c.snapshot.elim true (fun r => r.observation.revoked)

def stage (c : Context) : Stage (Grant × Nat) Unit Need where
  required := [.revocationSnapshot]
  run delivery := if delivery.1.actions.all (· == .read) = true ∧ delivery.2 ≤ c.openedAt ∧
      decideOpen delivery.1 c.reviewer c.tenant c.resource c.openedAt c.revoked = .opened then some () else none
  spec delivery _ := (∀ a ∈ delivery.1.actions, a = .read) ∧
    delivery.2 ≤ c.openedAt ∧ c.revoked = false ∧ c.reviewer = delivery.1.holder ∧
    Covers delivery.1 c.tenant c.resource .read c.openedAt
  correct := by
    intro g u
    cases u
    rw [← opened_iff]
    simp only [List.all_eq_true, beq_iff_eq]
    split <;> rename_i h
    · exact ⟨fun _ => h, fun _ => rfl⟩
    · simp [h]

end ReportReader
