import Lean.Data.Json

set_option warningAsError true
namespace Assurance

structure ExternalPremise (S E : Type) where
  name : String
  tenant : S → String
  supports : E → Bool

structure PremiseEvidence (S E : Type) where
  scope : S
  start : Nat
  expiry : Nat
  observation : E
  deriving Lean.FromJson

inductive PremiseStatus where
  | supported | missing | wrongTenant | wrongScope | future | expired | insufficient
  deriving DecidableEq, Lean.ToJson

def ExternalPremise.assess [DecidableEq S] (p : ExternalPremise S E) (wanted : S) (now : Nat)
    (record : Option (PremiseEvidence S E)) : PremiseStatus :=
  match record with
  | none => .missing
  | some r =>
    if p.tenant r.scope ≠ p.tenant wanted then .wrongTenant
    else if r.scope ≠ wanted then .wrongScope
    else if now < r.start then .future
    else if r.expiry ≤ now then .expired
    else if p.supports r.observation then .supported else .insufficient

theorem ExternalPremise.supported_iff [DecidableEq S] (p : ExternalPremise S E)
    (wanted : S) (now : Nat) (record : Option (PremiseEvidence S E)) :
    p.assess wanted now record = .supported ↔ ∃ r, record = some r ∧ r.scope = wanted ∧
      r.start ≤ now ∧ now < r.expiry ∧ p.supports r.observation = true := by
  cases record with
  | none => simp [assess]
  | some r =>
    by_cases same : r.scope = wanted
    · by_cases early : now < r.start
      · simp [assess, same, early, Nat.not_le_of_gt early]
      · by_cases ended : r.expiry ≤ now
        · simp [assess, same, early, ended, Nat.not_lt_of_ge ended]
        · cases ok : p.supports r.observation <;>
            simp [assess, same, early, ended, Nat.le_of_not_lt early, Nat.lt_of_not_ge ended, ok]
    · by_cases tenant : p.tenant r.scope = p.tenant wanted <;> simp [assess, same, tenant]

structure PremiseDependency (S E : Type) (claim : Prop) where
  premise : ExternalPremise S E
  theoremName : String
  checked : claim

def PremiseDependency.report [DecidableEq S] (d : PremiseDependency S E claim) (wanted : S)
    (now : Nat) (record : Option (PremiseEvidence S E)) : Lean.Json :=
  let status := d.premise.assess wanted now record
  Lean.Json.mkObj [("guarantee", Lean.toJson d.theoremName), ("premise", Lean.toJson d.premise.name),
    ("proof", "checked"), ("applicability", if status = .supported then "supported" else "needsReview"),
    ("reason", Lean.toJson status)]

end Assurance
