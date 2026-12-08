import AssuranceLean
open Assurance.Payment.Workflow

-- Both capabilities are present, but the program omits the required audit.
example : (execute ⟨true, true⟩ ⟨true, true, 0⟩ [.charge]).toOption.isSome = true := by decide
