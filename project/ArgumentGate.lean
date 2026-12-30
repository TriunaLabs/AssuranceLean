import AssuranceLean.Arguments
open Lean Assurance.Knowledge Assurance.Arguments Assurance.Revalidation

structure Query where
  cutoff : Nat
  atTime : Nat
  facts : List Fact
  claims : List Claim
  targets : List String
  pins : List Pin
  deriving FromJson

def result (s : Snapshot) (graph : List Claim) (c : Claim) : Json :=
  let known := grounds s graph c
  let routes := (c.arguments.filter (fires s known)).map Argument.name
  let limited := (c.arguments.filter fun a => !a.guards.isEmpty && fits s known a).map Argument.name
  let blockers := c.defeaters.filter (adverse s)
  let usable := supported s known c
  let empirical := if !blockers.isEmpty then "contradicted" else if !routes.isEmpty then "observed"
                   else if !limited.isEmpty then "conditional" else "unresolved"
  Json.mkObj [
    ("claim", toJson c.name), ("routes", toJson routes), ("conditional", toJson limited),
    ("defeaters", toJson blockers), ("empirical", toJson empirical),
    ("correspondence", toJson (s.lookup c.mapping)), ("coverage", toJson (s.lookup c.coverage)),
    ("review", toJson (s.lookup c.review)), ("applicable", toJson usable),
    ("ready", toJson (reviewReady s known c)), ("action", toJson "hold")]

def main : IO Unit := do
  let line ← (← IO.getStdin).getLine
  let q ← IO.ofExcept ((Json.parse line).bind (fromJson? (α := Query)))
  let s : Snapshot := ⟨q.cutoff, q.atTime, q.facts⟩
  let results := (q.claims.filter (fun c => q.targets.contains c.name)).map (result s q.claims)
  IO.println (Json.mkObj [("states", toJson (q.pins.map s.lookup)), ("claims", toJson results)]).compress
