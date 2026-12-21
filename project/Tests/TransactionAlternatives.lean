import Tests.StoreConformance

set_option warningAsError true

open ClaimExamples ConcurrentReview StoreConformance
namespace TransactionAlternatives

/-- The original 666 schedules plus a writer that republishes the same
values at a new revision. A phase check alone cannot detect that change. -/
def suite := work ++ runs [.publish .republish]

inductive Fault where
  | overwritten | stale | unsupported
  deriving DecidableEq

/-- Inspect every committed state, even after divergence from the reference.
A retained old receipt is historical. It is stale only if issued against an
obsolete revision in this step. -/
def fault (c : Claim) (edge : Edge) : Option Fault :=
  let before := edge.1
  let after := edge.2.2
  let changed := before.receipt != after.receipt
  let record := fun p : Nat × Nat => Assurance.EvidenceCandidates.Record.mk p.1 p.2
  let data : Temporal.Snapshot := ⟨⟨after.left.map record, after.right.map record⟩, after.tick⟩
  if changed && before.receipt.isSome then some .overwritten
  else if changed && after.receipt.any (fun r => r.2 != after.revision) then some .stale
  else if after.phase == .approved && !Temporal.supported c data then some .unsupported
  else none

def firstFault (c : Claim) (es : List Edge) :=
  (es.zipIdx 1).findSome? fun (e, i) => (fault c e).map fun f => (i, f)

/-- Equal observations share one certificate within a schedule. Indices
are one-based. A zero difference means the entire trace conforms. -/
structure Group where
  implementations : List Nat
  edges : List Edge
  difference : Nat
  violation : Option (Nat × Fault)

def connected (state : Row) : List Edge → Bool
  | [] => true
  | (before, _, after) :: rest => decide (state = before) && connected after rest

def check (c : Claim) (ops : List Op) (g : Group) : Bool :=
  let k := g.difference
  let es := g.edges
  operations es == ops && connected (start c) es && !g.implementations.isEmpty &&
    (!g.implementations.contains 0 || k == 0) &&
    (if k == 0 then conforms c es
     else decide (k ≤ es.length) && conforms c (es.take (k - 1)) && !conforms c (es.take k)) &&
    firstFault c es == g.violation

def complete (c : Claim) (ops : List Op) (groups : List Group) : Bool :=
  let ids := groups.flatMap Group.implementations
  ids.length == 16 && (List.range 16).all ids.contains && groups.all (check c ops)

def verified (c : Claim) (matrix : List (List Group)) : Bool :=
  matrix.length == suite.length && (suite.zip matrix).all fun (ops, groups) => complete c ops groups

/-- Match every recovered live history to a controlled execution for
the same SQL implementation, including the committed state at each step. -/
def liveMatches (matrix : List (List Group)) (races : List (List (Nat × List Edge))) : Bool :=
  races.length == 16 && races.zipIdx.all fun (runs, impl) =>
    runs.length == 8 && runs.all fun (i, es) =>
      (matrix.getD i []).any fun g => g.implementations.contains impl && decide (g.edges = es)

def exposes (groups : List Group) : List Nat :=
  groups.flatMap fun g => if g.violation.isSome then g.implementations else []

/-- The two schedules together expose every implementation with a safety
violation. There is at least one such implementation and no single schedule
covers all of them. The target set is checked against the whole matrix. -/
def minimumPair (matrix : List (List Group)) (targets : List Nat) (i j : Nat) : Bool :=
  let masks := matrix.map exposes
  let pair := masks.getD i [] ++ masks.getD j []
  i != j && i < masks.length && j < masks.length && !targets.isEmpty &&
    targets.all pair.contains &&
    masks.all fun mask => mask.all targets.contains && !(targets.all mask.contains)

-- A claimed finding must point to the exact first difference. A later
-- correction does not excuse an earlier divergence.
def broken : List Edge := [(start research, .read .alice, start research)]
example : check research [.read .alice] ⟨[1], broken, 1, none⟩ = true := by decide +kernel
example : check research [.read .alice] ⟨[1], broken, 0, none⟩ = false := by decide +kernel
example : check research [.read .alice] ⟨[1], broken, 2, none⟩ = false := by decide +kernel
example : check research [.read .alice] ⟨[1], broken, 1, some (1, .stale)⟩ = false := by decide +kernel
example : check research [.read .alice, .read .bob] ⟨[1], broken ++
    [(start priorUse, .read .bob, start priorUse)], 1, none⟩ = false := by decide +kernel
example : complete research [.read .alice] [⟨[1], broken, 1, none⟩] = false := by decide +kernel

#eval IO.println (Lean.toJson suite).compress

end TransactionAlternatives
