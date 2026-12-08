import AssuranceLean.Core
set_option warningAsError true
namespace Assurance

/-- An identifier model; production requires cryptographic digests and authenticated time. -/
structure Scope where
  tenant : Nat
  artifact : Nat
  snapshot : Nat
  deriving DecidableEq, Repr

structure Lease where
  scope : Scope
  issued : Nat
  expires : Nat
  deriving Repr

/-- Historical validation is an explicit external premise, not a theorem of cryptography. -/
structure Attested (trusted : Lease → Prop) (l : Lease) : Prop where
  accepted : trusted l

/-- Current applicability is distinct from historical authenticity. -/
def Applicable (l : Lease) (wanted : Scope) (now : Nat) : Prop :=
  l.scope = wanted ∧ l.issued ≤ now ∧ now < l.expires

instance (l : Lease) (wanted : Scope) (now : Nat) : Decidable (Applicable l wanted now) :=
  inferInstanceAs (Decidable (l.scope = wanted ∧ l.issued ≤ now ∧ now < l.expires))

def applicable (l : Lease) (wanted : Scope) (now : Nat) : Bool :=
  decide (Applicable l wanted now)

/-- The logical permit is conditional on an explicit trust premise. -/
structure Authority (trusted : Lease → Prop) (l : Lease) (wanted : Scope) (now : Nat) : Prop where
  historical : Attested trusted l
  current : Applicable l wanted now

/-- Check fresh scope/time while preserving the external trust assumption. -/
def gate {trusted : Lease → Prop} {l : Lease} (h : Attested trusted l)
    (wanted : Scope) (now : Nat) : Option (PLift (Authority trusted l wanted now)) :=
  if a : Applicable l wanted now then some ⟨⟨h, a⟩⟩ else none

end Assurance
