import AssuranceLean
open Assurance.Payment.Workflow

-- The request and program are valid. Only the audit capability is missing.
example : (execute ⟨true, false⟩ ⟨true, true, 0⟩ [.charge, .audit]).toOption.isSome =
    true := by decide
