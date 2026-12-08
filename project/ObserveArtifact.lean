import AssuranceRuntime.ArtifactObservation

open Lean AssuranceRuntime.ArtifactObservation

def main : IO Unit := do
  let line ← (← IO.getStdin).getLine
  let evidence ← IO.ofExcept (Json.parse line >>= fromJson? (α := Evidence))
  IO.println <| match evaluate evidence with
    | .matched => "matched"
    | .mismatch => "mismatch"
    | .indeterminate => "indeterminate"
