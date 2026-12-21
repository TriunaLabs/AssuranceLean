import AssuranceLean.AutomaticRevalidation

set_option warningAsError true

namespace Assurance.Knowledge
open Revalidation

/-- A checked discovery is historical. Its present use has a separate lifetime. -/
inductive Finding where
  | counterexample (schedule step : Nat)
  | bounded (controlled live : Nat)
  deriving DecidableEq, Repr

/-- The identity is deliberately independent of local trial numbers. -/
structure Entry (Key : Type) where
  workspace : String
  profile : String
  contract : String
  key : Key
  finding : Finding

structure Snapshot where
  cutoff : Nat
  tick : Nat
  facts : List Fact

def Snapshot.lookup (s : Snapshot) (pin : Pin) : Status :=
  status pin s.cutoff s.tick s.facts

/-- Every declared dependency is required. An empty manifest cannot authorize use. -/
def current (s : Snapshot) (pins : List Pin) : Bool :=
  !pins.isEmpty && pins.all fun p => decide (s.lookup p = .supported)

theorem requires_support {s : Snapshot} {pins : List Pin} (h : current s pins = true)
    {p : Pin} (hp : p ∈ pins) : s.lookup p = .supported := by
  simp only [current, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.2 p hp

theorem unchanged {a b : Snapshot} {pins : List Pin}
    (quiet : ∀ p ∈ pins, a.lookup p = b.lookup p) : current a pins = current b pins := by
  apply Bool.eq_iff_iff.mpr
  simp only [current, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  exact and_congr_right fun _ => forall_congr' fun p =>
    forall_congr' fun hp => by rw [quiet p hp]

end Assurance.Knowledge
