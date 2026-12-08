import ReportIssuer
import ReportReader

set_option warningAsError true
namespace ReportComposition
open Assurance AssuranceLib.Composition AssuranceRuntime.LLMContracts.Handoffs

abbrev Need := Sum ReportIssuer.Need ReportReader.Need
abbrev parentEvidence : Need := .inl .authenticatedParent
abbrev revocationEvidence : Need := .inr .revocationSnapshot

structure Review where
  request : ReportIssuer.Request
  parentAudit : Option (PremiseEvidence Grant ReportIssuer.Audit)
  reader : ReportReader.Context
  declared : List Need

def status (v : Review) : Need → PremiseStatus
  | .inl .authenticatedParent =>
    ReportIssuer.authenticatedParent.assess v.request.parent v.request.issuedAt v.parentAudit
  | .inr .revocationSnapshot =>
    ReportReader.revocationSnapshot.assess v.request.child v.reader.openedAt v.reader.snapshot

def run (v : Review) :=
  compose ReportIssuer.stage (ReportReader.stage v.reader) v.declared (status v) v.request

/-- A read succeeds exactly when the deployment retains both applicable premises and
    the issuer's actual delivery meets the reader's contract. -/
theorem opened_iff (v : Review) :
    run v = .ok () ↔
    (parentEvidence ∈ v.declared ∧ status v parentEvidence = .supported) ∧
    (revocationEvidence ∈ v.declared ∧ status v revocationEvidence = .supported) ∧
    (v.request.actor = v.request.parent.holder ∧ .delegate ∈ v.request.parent.actions ∧
      Active v.request.child v.request.issuedAt ∧ Within v.request.child v.request.parent) ∧
    ((∀ a ∈ v.request.child.actions, a = .read) ∧
      v.request.issuedAt ≤ v.reader.openedAt ∧ v.reader.revoked = false ∧
      v.reader.reviewer = v.request.child.holder ∧
      Covers v.request.child v.reader.tenant v.reader.resource .read v.reader.openedAt) := by
  rw [run, compose_ok_iff]
  change ((∀ p ∈ [parentEvidence, revocationEvidence], p ∈ v.declared ∧ status v p = .supported) ∧ _) ↔ _
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  constructor
  · rintro ⟨⟨ha, hb⟩, delivery, ⟨heq, hi⟩, hr⟩
    subst delivery
    exact ⟨ha, hb, hi, hr⟩
  · rintro ⟨ha, hb, hi, hr⟩
    exact ⟨⟨ha, hb⟩, (v.request.child, v.request.issuedAt), ⟨rfl, hi⟩, hr⟩

theorem opened_within_parent (v : Review) (opened : run v = .ok ()) :
    Covers v.request.parent v.reader.tenant v.reader.resource .read v.reader.openedAt := by
  obtain ⟨_, _, ⟨_, _, _, within⟩, _, _, _, _, use⟩ := (opened_iff v).mp opened
  exact covers_parent within use

theorem cannot_drop_snapshot (v : Review) (omitted : revocationEvidence ∉ v.declared) :
    run v ≠ .ok () := fun opened => omitted ((opened_iff v).mp opened).2.1.1

theorem cannot_widen_authority (v : Review) (wider : ¬ Within v.request.child v.request.parent) :
    run v ≠ .ok () := fun opened => wider ((opened_iff v).mp opened).2.2.1.2.2.2

end ReportComposition
