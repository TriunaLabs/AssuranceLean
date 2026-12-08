import AssuranceLean.Deployment
open Lean Assurance.Deployment

def main : IO Unit := do
  let line ← (← IO.getStdin).getLine
  let result := Json.parse line >>= (fromJson? (α := Input))
  match result with
  | .error msg => throw (IO.userError msg)
  | .ok input =>
    IO.println (match evaluate input with
      | .accept => "accept"
      | .wrongCI => "wrongCI"
      | .wrongAction => "wrongAction"
      | .expired => "expired"
      | .tooEarly => "tooEarly"
      | .testsFailed => "testsFailed"
      | .wrongDigest => "wrongDigest"
      | .wrongScope => "wrongScope")

