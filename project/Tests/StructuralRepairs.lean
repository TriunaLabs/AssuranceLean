import Tests.TransactionRepairs

set_option warningAsError true
open ClaimExamples StoreConformance TransactionAlternatives TransactionRepairs
namespace StructuralRepairs

/-- Five slices of an INSERT ... SELECT ... ON CONFLICT and a publication UPDATE. -/
structure Program where
  selection : String
  onConflict : String
  action : String
  update : String
  condition : String

inductive Site where
  | predicate | conflict | assignment
  deriving DecidableEq

structure Proposal where
  site : Site
  fragment : String
  schedule : Nat
  step : Nat
  failure : Fault

def render (p : Program) : String × String :=
  (p.selection ++ p.onConflict ++ p.action, p.update ++ p.condition)

def applyEdit (p : Program) (e : Proposal) : Program :=
  match e.site with
  | .predicate => {p with selection := p.selection ++ " AND " ++ e.fragment}
  | .conflict => {p with action := e.fragment}
  | .assignment => {p with update := p.update ++ "," ++ e.fragment}

/-- Validate the reported failed requirement and the operation that motivates
each edit using the original checked histories, including the fault step. -/
def motivated (matrix : List (List Group)) (src : Nat) (e : Proposal) : Bool :=
  (matrix.getD e.schedule []).any fun g =>
    g.implementations.contains src && decide (g.violation = some (e.step, e.failure)) &&
    (g.edges[e.step - 1]?).any fun edge =>
      match e.failure, edge.2.1, e.site with
      | .unsupported, .publish _, .assignment => true
      | .overwritten, .commit _, .conflict => true
      | .overwritten, .commit _, .predicate => true
      | .stale, .commit _, .predicate => true
      | _, _, _ => false

structure Failure where
  schedule : Nat
  step : Nat
  edges : List Edge

structure Trial where
  sql : String × String
  rejection : Option Failure

def counterexample (c : Claim) (f : Failure) : Bool :=
  let es := f.edges
  decide (0 < f.step ∧ f.step ≤ es.length) &&
    decide (suite[f.schedule]? = some (operations es)) &&
    connected (start c) es && conforms c (es.take (f.step - 1)) && !conforms c (es.take f.step)

/-- Trial numbers are local to one run. Every passing trial needs a complete
fresh replay and every failed trial needs a concrete nonconforming prefix. -/
def evidence (c : Claim) (trials : List Trial) (fresh : List Replay) : Bool :=
  let ids := trials.zipIdx.filterMap fun (t, i) => if t.rejection.isNone then some i else none
  fresh.map Replay.target == ids &&
    trials.all (fun t => t.rejection.all (counterexample c)) &&
    fresh.all fun r =>
      r.controlled.length == suite.length &&
      (suite.zip r.controlled).all (fun (ops, es) =>
        operations es == ops && conforms c es && (firstFault c es).isNone) &&
      r.live.length == 8 && r.live.all fun (i, es) => decide (r.controlled[i]? = some es)

def choose : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, i :: rest => (choose k rest).map (i :: ·) ++ choose (k + 1) rest

structure Search where
  source : Nat
  program : Program
  edits : List Proposal
  cost : Nat
  tested : List (List Nat × Nat)
  winners : List (List Nat)

/-- Enumerate all subsets through the proposed cost. Reconstruct each SQL
pair from the selected fragments and check all equal-cost successes. -/
def minimum (trials : List Trial) (s : Search) : Bool :=
  let space := (List.range (s.cost + 1)).flatMap fun k => choose k (List.range s.edits.length)
  let successes := s.tested.filterMap fun (ids, n) =>
    if trials[n]?.any (fun t => t.rejection.isNone) then some ids else none
  s.cost > 0 && !s.winners.isEmpty &&
    s.tested.map Prod.fst == space && successes == s.winners &&
    successes.all (fun ids => ids.length == s.cost) &&
    s.tested.all fun (ids, n) =>
      let edits := ids.filterMap fun i => s.edits[i]?
      (trials[n]?).any fun t => decide (render (edits.foldl applyEdit s.program) = t.sql)

def checked (matrix : List (List Group)) (trials : List Trial) (cases : List Search) : Bool :=
  let eligible := passing matrix
  cases.map Search.source == family.filter (fun i => !eligible.contains i) &&
    cases.all fun s => s.edits.all (motivated matrix s.source) && minimum trials s

example : choose 2 [0,1,2] = [[0,1],[0,2],[1,2]] := by decide +kernel
example : counterexample research ⟨0, 1, []⟩ = false := by decide +kernel
example : evidence priorUse [⟨("insert", "update"), none⟩] [] = false := by decide +kernel

end StructuralRepairs
