import AssuranceLean.Syntax
set_option warningAsError true
namespace Assurance.Payment

structure Request where
  authorized : Bool
  encrypted : Bool
  count : Nat
  deriving Repr

def charge (r : Request) : Outcome Nat :=
  if r.authorized && r.encrypted && r.count == 0 then
    ⟨r.count + 1, ["charge", "audit"]⟩
  else ⟨r.count, []⟩

def safe (r : Request) (o : Outcome Nat) : Prop :=
  o.value ≤ 1 ∧ r.count ≤ o.value ∧
  (o.value = r.count → o.effects = []) ∧
  (r.count < o.value → r.authorized = true ∧ r.encrypted = true ∧
    o.effects = ["charge", "audit"]) ∧
  (r.authorized = true → r.encrypted = true → r.count = 0 → o.value = 1)

instance (r : Request) (o : Outcome Nat) : Decidable (safe r o) := by
  unfold safe
  infer_instance

assurance_contract payment (Request) (Nat)
  requires (fun r => r.count ≤ 1)
  ensures safe

theorem charge_safe (r : Request) (h : r.count ≤ 1) : safe r (charge r) := by
  rcases r with ⟨a, e, n⟩
  cases a <;> cases e <;> by_cases hz : n = 0 <;>
    simp_all [safe, charge] <;> omega

assurance_certify verifiedPayment for payment using charge proof charge_safe

end Assurance.Payment
