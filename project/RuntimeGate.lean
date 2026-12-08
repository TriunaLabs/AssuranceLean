import AssuranceRuntime.Authority
open Lean AssuranceRuntime
def main : IO Unit := do
  let text ← (← IO.getStdin).getLine
  let i ← IO.ofExcept (Json.parse text >>= fromJson? (α := Input))
  IO.println (toJson (plan i)).compress

