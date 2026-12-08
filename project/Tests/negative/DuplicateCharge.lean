import AssuranceLean
open Assurance.Payment.Workflow

-- Attempt to commit a second charge after a fully audited first charge.
example : (execute ⟨true, true⟩ ⟨true, true, 0⟩ [.charge, .audit, .charge, .audit]).toOption.isSome =
    true := by decide
