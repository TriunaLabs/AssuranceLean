import AssuranceLean
open Assurance Assurance.Payment
-- A false implementation has no charge increment but emits a forbidden effect.
example : safe ⟨false, false, 0⟩ ⟨0, ["charge"]⟩ := by decide
