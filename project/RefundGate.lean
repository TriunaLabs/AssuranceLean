import AssuranceRuntime.Refunds

open Lean AssuranceRuntime.Refunds

structure Input where
  captured : Nat
  ledger : List Request
  request : Request
  deriving FromJson

def main : IO Unit := do
  let raw ← (← IO.getStdin).getLine
  let json ← IO.ofExcept (Json.parse raw)
  let i ← IO.ofExcept (fromJson? (α := Input) json)
  let result := decideRefund i.captured (i.ledger.map Request.entry) i.request
  IO.println <| match result with
    | .book => "book"
    | .replay => "replay"
    | .refuse => "refuse"
