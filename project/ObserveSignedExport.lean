import AssuranceRuntime.ExportProvenance
open Lean AssuranceRuntime.ExportProvenance

def main : IO Unit := do
  let input ← IO.ofExcept <| Json.parse (← (← IO.getStdin).getLine) >>= fromJson? (α := Input)
  IO.println <| match Export.evaluate input with
    | .matched => "matched"
    | .mismatch => "mismatch"
    | .indeterminate => "indeterminate"
