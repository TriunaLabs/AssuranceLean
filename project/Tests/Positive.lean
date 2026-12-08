import IncrementTest.Solution
set_option warningAsError true
open Assurance

assurance_contract twice (Nat) (Nat)
  requires (fun _ => True)
  ensures (fun n o => o.value = n + 2 ∧ o.effects = ["inc", "inc"])

def twiceVerified : Verified twice :=
  compose incVerified incVerified (by intro _ _; trivial)
    (by intro _ _ _; trivial)
    (by
      intro a b z hb hz
      change b.value = a + 1 ∧ b.effects = ["inc"] at hb
      change z.value = b.value + 1 ∧ z.effects = ["inc"] at hz
      change z.value = a + 2 ∧ b.effects ++ z.effects = ["inc", "inc"]
      constructor
      · have h₁ := hb.1
        have h₂ := hz.1
        omega
      · simp [hb.2, hz.2])

example : (invoke twiceVerified 5 True.intro).val.value = 7 := by assurance_step
example : (invoke twiceVerified 5 True.intro).val.effects = ["inc", "inc"] := by assurance_step
example : (Payment.verifiedPayment.run ⟨true, true, 0⟩).value = 1 := by assurance_step
example : (Payment.verifiedPayment.run ⟨false, true, 0⟩).value = 0 := by assurance_step
example : (Payment.verifiedPayment.run ⟨true, true, 1⟩).value = 1 := by assurance_step

def lease : Lease := ⟨⟨1, 7, 3⟩, 10, 20⟩
example : applicable lease ⟨1, 7, 3⟩ 10 = true := by decide
example : applicable lease ⟨1, 7, 3⟩ 19 = true := by decide
example : applicable lease ⟨1, 7, 3⟩ 20 = false := by decide
example : applicable lease ⟨1, 7, 3⟩ 9 = false := by decide
example : applicable lease ⟨2, 7, 3⟩ 12 = false := by decide
example : applicable lease ⟨1, 8, 3⟩ 12 = false := by decide
example : applicable lease ⟨1, 7, 4⟩ 12 = false := by decide

-- No bound on number of steps; this theorem is reusable for arbitrary traces.
def step (a b : Nat) : Prop := b = a + 1
example {a b : Nat} (tr : Trace step a b) (h : a ≥ 5) : b ≥ 5 := by
  apply trace_preserves (P := fun n => n ≥ 5) (step := step) _ tr h
  intro s t edge hs
  change t = s + 1 at edge
  omega

-- A named, explicit external premise; expiration does not erase historical proof.
example (trusted : Lease → Prop) (h : Attested trusted lease) :
    Attested trusted lease ∧ ¬ Applicable lease ⟨1, 7, 3⟩ 20 := by
  exact ⟨h, by decide⟩

#print axioms Assurance.compose
#print axioms Assurance.trace_preserves
#print axioms Assurance.Payment.charge_safe
#print axioms Assurance.Payment.verifiedPayment
#print axioms twiceVerified
#print axioms incrementCorrect
#print axioms Assurance.gate

assurance_theorem exampleReusable : ∀ n : Nat, n ≤ n + 1
  proof (by intro n; omega)
#print axioms exampleReusable

example : Payment.safe ⟨true, true, 0⟩ ⟨1, ["charge", "audit"]⟩ := by decide
#eval (Payment.verifiedPayment.run ⟨true, true, 0⟩).value

section TypedPayment
open Payment.Workflow

private def fresh : Payment.Request := ⟨true, true, 0⟩
private def both : Capabilities := ⟨true, true⟩

example : runPayment both fresh = .ok ⟨true, [.charge, .audit]⟩ := rfl
example : runPayment both { fresh with count := 1 } = .ok ⟨true, []⟩ := rfl
example : runPayment both { fresh with authorized := false } = .ok ⟨false, []⟩ := rfl
example : runPayment both { fresh with count := 2 } = .error .invalidCount := rfl
example : execute both fresh [.charge, .audit, .charge, .audit] = .error .duplicateCharge := rfl
example : execute both fresh [.charge] = .error .missingAudit := rfl
example : runPayment ⟨true, false⟩ fresh = .error (.denied .audit) := rfl
example : runPayment ⟨false, true⟩ fresh = .error (.denied .charge) := rfl
example : execute both { fresh with authorized := false } [.charge, .audit] =
    .error .unauthorized := rfl
example : execute both { fresh with encrypted := false } [.charge, .audit] =
    .error .unencrypted := rfl
example : execute both fresh [.audit, .charge] = .error .unexpectedAudit := rfl

-- Record the actual receipt and all three control outcomes in the native report.
#eval runPayment both fresh
#eval execute both fresh [.charge, .audit, .charge, .audit]
#eval execute both fresh [.charge]
#eval runPayment ⟨true, false⟩ fresh

#print axioms Assurance.Payment.Workflow.execute_iff
#print axioms Assurance.Payment.Workflow.refines_verifiedPayment
end TypedPayment

#print axioms AssuranceLib.accepted_guard
#print axioms Assurance.Payment.Workflow.payment_guard
#print axioms Assurance.Deployment.accept_iff
#print axioms Assurance.Deployment.request_guard
#print axioms Assurance.Deployment.reachable_sound
#print axioms Assurance.Deployment.rejected_stays_empty
#print axioms Assurance.Deployment.accepted_stays_one

#print axioms Assurance.Deployment.plan_creates_iff
#print axioms Assurance.Deployment.fresh_plan_refines_commit

#print axioms Assurance.Deployment.journal_complete
