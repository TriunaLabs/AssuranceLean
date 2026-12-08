/-- The release specification. This module uses only Lean's implicit prelude. -/
def IncrementStatement (output : Nat → Nat) : Prop :=
  ∀ input, output input = input + 1
