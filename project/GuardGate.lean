import AssuranceRuntime.GuardedReview
open Lean AssuranceRuntime.Guarded

structure Query where
  phase : Phase
  input : Check
  deriving FromJson

def main : IO Unit := do
  let line ← (← IO.getStdin).getLine
  let qs ← IO.ofExcept ((Json.parse line).bind (fromJson? (α := Array Query)))
  IO.println (toJson (qs.map fun q => step q.phase q.input)).compress
