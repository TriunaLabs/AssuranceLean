import AssuranceRuntime.RefundRequirement

set_option warningAsError true
open Lean Elab Command Meta
open AssuranceRuntime.Refunds

run_cmd
  let rows ← liftTermElabM do
    let mut result : List (String × String × List String) := []
    for name in [``refund_book_iff, ``refund_history_within, ``competing_refund_cannot_book] do
      let .thmInfo info ← getConstInfo name | throwError "expected a theorem"
      let axioms := (← collectAxioms name).toList.map Name.toString |>.mergeSort
      unless axioms.all (["propext", "Quot.sound", "Classical.choice"].contains ·) do
        throwError "disallowed axioms for {name}: {axioms}"
      result := result ++ [(name.toString, reprStr info.type, axioms)]
    return result
  elabCommand (← `(def $(mkIdent `refundTypes) : List (String × String × List String) := $(quote rows)))

def main (args : List String) : IO Unit := do
  let [python] := args | throw <| IO.userError "expected a Python interpreter path"
  let mut theorems := #[]
  for (name, statement, axioms) in refundTypes do
    let hash ← IO.Process.run { cmd := python, args := #["-I", "-c",
      "import hashlib,sys; print(hashlib.sha256(sys.stdin.buffer.read()).hexdigest())"] } (some statement)
    theorems := theorems.push <| Json.mkObj [("name", toJson name),
      ("statementSha256", toJson hash.trimAscii.toString), ("axioms", toJson axioms)]
  let req := LanguageWalkthrough.RefundLimitV1
  IO.println (Json.mkObj [("requirement", Json.mkObj [("id", toJson req.id),
    ("revision", toJson req.revision)]), ("theorems", Json.arr theorems)]).compress
