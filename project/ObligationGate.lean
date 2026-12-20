import AssuranceLean.Obligations
open Lean Assurance.Revalidation.Obligations

def main : IO Unit := do
  let line ← (← IO.getStdin).getLine
  let s ← IO.ofExcept ((Json.parse line).bind (fromJson? (α := Snapshot)))
  let rows := s.graph.map fun node => (node.name, Json.mkObj [
    ("paths", toJson (paths s.graph s.graph.length node.name)),
    ("duties", toJson (derive s node.name))])
  IO.println (Json.mkObj rows).compress
