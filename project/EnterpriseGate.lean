import AssuranceLean.Rust
open Lean AssuranceLib.Enterprise

structure Case where
  account : Account
  request : Request
  deriving FromJson

structure Batch where
  cases : List Case
  deployments : List Deployment
  scores : List (List Observation)
  uses : List (List String)
  changed : List String
  deriving FromJson

def main : IO Unit := do
  let line ← (← IO.getStdin).getLine
  let q ← IO.ofExcept ((Json.parse line).bind (fromJson? (α := Batch)))
  IO.println (Json.mkObj [
    ("cases", toJson (q.cases.map fun c => step c.account c.request)),
    ("deployments", toJson (q.deployments.map eligible)),
    ("scores", toJson (q.scores.map score)),
    ("affected", toJson (q.uses.map fun u => affected u q.changed))]).compress
