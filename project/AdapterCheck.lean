import AssuranceRuntime.Adapter
open Lean AssuranceRuntime.Adapter
def main : IO Unit := do
  let s ← IO.ofExcept (Json.parse (← (← IO.getStdin).getLine) >>= fromJson? (α := Sample))
  IO.println (toJson (conforms s.id s.intent s.rows)).compress
