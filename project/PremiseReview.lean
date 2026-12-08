import AssuranceRuntime.OperationalPremises
open Lean AssuranceRuntime.OperationalPremises

def main : IO Unit := do
  let input ← IO.ofExcept <| Json.parse (← (← IO.getStdin).getLine) >>= fromJson? (α := Review)
  IO.println (review input).compress
