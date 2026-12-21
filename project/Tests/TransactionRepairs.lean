import Tests.TransactionAlternatives

set_option warningAsError true

open TransactionAlternatives StoreConformance ClaimExamples
namespace TransactionRepairs

/-- SQL IDs encode omitted protections, from the high bit to the low bit.
An edit toggles exactly one choice, regardless of statement length. -/
inductive Edit where
  | revision | pending | preserve | atomic
  deriving DecidableEq, Repr

def choices : List (Edit × Nat) := [(.revision, 3), (.pending, 2), (.preserve, 1), (.atomic, 0)]

def changes (src dst : Nat) : List Edit :=
  choices.filterMap fun (e, bit) =>
    if src.testBit bit != dst.testBit bit then some e else none

def family := List.range 16

/-- Use every group of the checked matrix. Even a divergence without a
visible safety fault disqualifies a target. Completeness is proved by the
imported VariantReplay certificate for the same matrix. -/
def passing (matrix : List (List Group)) : List Nat :=
  family.filter fun i => matrix.all fun groups =>
    groups.any fun g => g.implementations.contains i && g.difference == 0 && g.violation.isNone

abbrev Patch := Nat × List Edit
abbrev Solution := Nat × Nat × List Patch

/-- A solution must include all and only the closest eligible designs,
in SQL ID order. Checking against every distance excludes cheaper repairs. -/
def checkOne (eligible : List Nat) (s : Solution) : Bool :=
  let (src, cost, alternatives) := s
  let edits := eligible.map fun dst => (dst, changes src dst)
  !alternatives.isEmpty && edits.all (fun p => cost ≤ p.2.length) &&
    decide (alternatives = edits.filter (fun p => p.2.length == cost))

def checkAll (eligible : List Nat) (solutions : List Solution) : Bool :=
  solutions.map Prod.fst == family.filter (fun i => !eligible.contains i) &&
    solutions.all (checkOne eligible)

/-- A counterexample for each rejected design also witnesses why that
design cannot serve as a cheaper alternative for any other source. -/
def witnesses (matrix : List (List Group)) (solutions : List Solution)
    (examples : List (Nat × Nat × Nat × Fault)) : Bool :=
  examples.map Prod.fst == solutions.map Prod.fst &&
    examples.all fun (src, schedule, step, defect) =>
      (matrix.getD schedule []).any fun g =>
        g.implementations.contains src && decide (g.violation = some (step, defect))

structure Replay where
  target : Nat
  controlled : List (List Edge)
  live : List (Nat × List Edge)

/-- Re-run each distinct synthesized target once. Check every fresh
controlled history against the model and every race against its history. -/
def rechecked (c : Claim) (solutions : List Solution) (runs : List Replay) : Bool :=
  let targets := solutions.flatMap fun s => s.2.2.map Prod.fst
  let ids := runs.map Replay.target
  ids == family.filter targets.contains &&
    runs.all fun r =>
      r.controlled.length == suite.length &&
      (suite.zip r.controlled).all (fun (ops, es) =>
        operations es == ops && conforms c es && (firstFault c es).isNone) &&
      r.live.length == 8 && r.live.all fun (i, es) => decide (r.controlled[i]? = some es)

-- Reject a missing tie, a valid but nonminimal rollback, a wrong edit,
-- an unsafe destination and an omitted source.
example : checkOne [0, 2, 4] (6, 1, [(2, [.pending]), (4, [.preserve])]) = true := by decide +kernel
example : checkOne [0, 2, 4] (6, 1, [(2, [.pending])]) = false := by decide +kernel
example : checkOne [0, 2, 4] (6, 2, [(0, [.pending, .preserve])]) = false := by decide +kernel
example : checkOne [0, 2, 4] (3, 1, [(2, [.revision])]) = false := by decide +kernel
example : checkOne [0, 2, 4] (3, 1, [(1, [.preserve])]) = false := by decide +kernel
example : checkAll [0, 2, 4] [] = false := by decide +kernel
example : rechecked research [(3, 1, [(2, [.atomic])])] [] = false := by decide +kernel

end TransactionRepairs
