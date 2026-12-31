import AssuranceRuntime.CodeGuard
open Lean AssuranceRuntime.CodeGuard

structure Batch where
  reviews : List Review
  attempts : List Attempt
  variants : List Variant
  deriving FromJson

def main : IO Unit := do
  let line ← (← IO.getStdin).getLine
  let q ← IO.ofExcept ((Json.parse line).bind (fromJson? (α := Batch)))
  let results := q.variants.map fun v => Json.mkObj [
    ("debits", toJson (q.attempts.map (debit v))),
    ("witness", toJson (q.attempts.find? (violation v)))]
  IO.println (Json.mkObj [("eligible", toJson (q.reviews.map eligible)), ("results", toJson results)]).compress
