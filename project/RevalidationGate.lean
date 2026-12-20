import AssuranceLean.Revalidation
open Lean Assurance.Revalidation

structure Query where
  cutoff : Nat
  atTime : Nat
  facts : List Fact
  policies : Array (List (List Pin))
  deriving FromJson

def evaluate (q : Query) : Json :=
  Json.arr <| q.policies.map fun groups =>
    let rows := groups.map fun pins => pins.map fun p => status p q.cutoff q.atTime q.facts
    Json.mkObj [("ready", toJson (ready rows)), ("states", toJson rows)]

def main : IO Unit := do
  let line ← (← IO.getStdin).getLine
  let query ← IO.ofExcept ((Json.parse line).bind (fromJson? (α := Query)))
  IO.println (evaluate query).compress
