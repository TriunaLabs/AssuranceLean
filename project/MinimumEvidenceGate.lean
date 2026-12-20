import AssuranceLean.MinimumEvidence
open Lean Assurance.Revalidation.MinimumEvidence

structure Query where
  budget : Nat
  problem : Problem
  deriving FromJson

def plan (q : Query) : Json :=
  let pool := candidates q.problem
  let result := if 2 ^ pool.length > q.budget then Json.null else toJson (solve q.problem)
  Json.mkObj [("candidates", toJson pool), ("plans", result)]

def main : IO Unit := do
  let line ← (← IO.getStdin).getLine
  let qs ← IO.ofExcept ((Json.parse line).bind (fromJson? (α := Array Query)))
  IO.println (Json.arr (qs.map plan)).compress
