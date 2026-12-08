import AssuranceLean
open Assurance
-- A producer that guarantees zero cannot establish a positive input for its successor.
example : ∀ (b : Outcome Nat), b.value = 0 → b.value > 0 := by
  intro b h
  rw [h]
  decide
