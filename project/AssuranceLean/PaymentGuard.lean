import AssuranceLean.Guard
import AssuranceLean.PaymentWorkflow
set_option warningAsError true

namespace Assurance.Payment.Workflow
structure Invocation where
  caps : Capabilities
  request : Request
  program : List Effect

def committed (call : Invocation) : List Effect :=
  match execute call.caps call.request call.program with
  | .ok receipt => receipt.effects
  | .error _ => []

def permitted (call : Invocation) : Effect → Prop
  | .charge => call.caps.charge = true ∧ call.request.authorized = true ∧ call.request.encrypted = true
  | .audit => call.caps.audit = true

private theorem committed_permitted (call : Invocation) (e : Effect)
    (h : e ∈ committed call) : permitted call e := by
  unfold committed at h
  split at h
  next out success =>
    obtain ⟨effects, alternatives⟩ := (execute_iff _ _ _ _).mp success
    rw [effects] at h
    rcases alternatives with ⟨_, fresh⟩ | ⟨_, settled⟩
    · rcases fresh with ⟨empty, _⟩ | ⟨ops, _, auth, enc, charge, audit⟩
      · simp [empty] at h
      · cases e <;> simp_all [permitted]
    · obtain ⟨empty, _⟩ := settled
      simp [empty] at h
  next => simp at h

/-- Payment assumes authentic capabilities and that the interpreter receipt represents every committed effect, including on failure. -/
theorem payment_guard {xs : List Invocation} {c : Invocation} {e : Effect}
    (seen : (c, e) ∈ AssuranceLib.acceptedEffects committed xs) : permitted c e :=
  AssuranceLib.accepted_guard committed_permitted seen

end Assurance.Payment.Workflow

