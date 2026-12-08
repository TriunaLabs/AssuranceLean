import AssuranceLean
open Assurance
example (p : Nat → Nat → Nat → Prop) (h : Permit p 1 7 3) : Permit p 1 8 3 := h
