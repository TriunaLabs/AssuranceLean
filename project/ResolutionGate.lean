import AssuranceLean.Resolution

open Lean Assurance.Revalidation Assurance.Revalidation.Resolution

def checkReview (q : Request) : Json :=
  let original := baseRows q
  let remedy := remedyRows q
  let observed := q.remedy.map fun g => g.map fun p => status p q.cutoff q.atTime q.facts
  Json.mkObj [("eligible", toJson (eligible q)), ("closed", toJson (Resolution.close q)),
              ("original", toJson original), ("originalOK", toJson (original.map satisfied)),
              ("remedy", toJson remedy), ("remedyOK", toJson (remedy.map satisfied)),
              ("observed", toJson observed)]

def main : IO Unit := do
  let line ← (← IO.getStdin).getLine
  let qs ← IO.ofExcept ((Json.parse line).bind (fromJson? (α := Array Request)))
  IO.println (Json.arr (qs.map checkReview)).compress
