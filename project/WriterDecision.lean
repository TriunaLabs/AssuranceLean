import AssuranceLean.Writer
open Lean Assurance.Deployment

def main : IO Unit := do
  let data ← (← IO.getStdin).getLine
  let x ← IO.ofExcept (Json.parse data >>= fromJson? (α := Input))
  let plan := writePlan x
  let effect := match plan.creation with
    | none => Json.null
    | some (id, t) => Json.mkObj [("attempt", toJson id), ("worker", toJson t.worker),
        ("action", toJson t.action), ("environment", toJson t.environment), ("digest", toJson t.digest)]
  let reason := match plan.verdict with
    | .accept => "accept"
    | .wrongCI => "wrongCI"
    | .wrongAction => "wrongAction"
    | .testsFailed => "testsFailed"
    | .wrongDigest => "wrongDigest"
    | .wrongScope => "wrongScope"
    | .tooEarly => "tooEarly"
    | .expired => "expired"
  IO.println (Json.mkObj [("reason", toJson reason), ("creation", effect)]).compress

