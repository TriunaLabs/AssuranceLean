import AssuranceLean.EvidenceAdequacy

set_option warningAsError true
set_option maxHeartbeats 2000000
open Assurance.EvidenceAdequacy

namespace ClaimExamples

/-- Research joins a cohort manifest to an independent count by run ID.
Prior use joins a commercial transaction to an independently observed feature
effect by transaction ID. The subject of the signed review stays fixed. -/
structure Record where
  key : Nat
  value : Nat
  deriving Lean.ToJson, Repr

structure Evidence where
  left : Option Record
  right : Option Record
  deriving Lean.ToJson, Repr

structure Claim where
  expected : Nat × Nat
  other : Nat × Nat

-- Cohort 1 (patients), count 12. Cohort 2 is pooled.
def research : Claim := ⟨(1, 12), (2, 13)⟩
-- Operation 8, observed effect on build 42.
def priorUse : Claim := ⟨(8, 42), (9, 41)⟩

/-- Independent meaning of a claim. A missing join has no result. -/
def joined (e : Evidence) : Option (Nat × Nat) :=
  match e.left, e.right with
  | some a, some b => if a.key = b.key then some (a.value, b.value) else none
  | _, _ => none

inductive Check where
  | leftPresent | rightPresent | leftValue | rightValue | sameKey | firstKeyOnly
  deriving DecidableEq, Lean.ToJson, Repr

open Check
def pool := [leftPresent, rightPresent, leftValue, rightValue, sameKey, firstKeyOnly]

def test (c : Claim) (e : Evidence) : Check → Bool
  | leftPresent => e.left.isSome
  | rightPresent => e.right.isSome
  | leftValue => e.left.any (·.value == c.expected.1)
  | rightValue => e.right.any (·.value == c.expected.2)
  | sameKey => e.left.any fun a => e.right.any fun b => a.key == b.key
  | firstKeyOnly => e.left.any (·.key == 1)

def probe (c : Claim) (approved : Bool) (e : Evidence) (i : Nat) : Probe Check :=
  ⟨i, approved, joined e == some c.expected, pool.filter (test c e)⟩

def records (good other : Nat) : List (Option Record) :=
  [some ⟨1, good⟩, some ⟨1, other⟩, some ⟨2, good⟩, some ⟨2, other⟩, none]

def worlds (c : Claim) : List Evidence :=
  (records c.expected.1 c.other.1).flatMap fun a =>
    (records c.expected.2 c.other.2).map fun b => ⟨a,b⟩

def rows (c : Claim) (approved : Bool) :=
  (worlds c).zipIdx.map fun (e, i) => probe c approved e i

/-- A separate proof about the three-check policy, independent of the finite
search. It applies to arbitrary values and keys, including an absent record. -/
theorem exact_join (c : Claim) (approved : Bool) (e : Evidence) (i : Nat) :
    guarded [leftValue, rightValue, sameKey] (probe c approved e i) =
      (approved && (joined e == some c.expected)) := by
  rcases e with ⟨_ | a, _ | b⟩ <;>
    simp [guarded, probe, pool, test, joined, Option.any] <;> grind

def report (c : Claim) (approved : Bool) : Lean.Json :=
  let ps := rows c approved
  let solutions := repairs ps pool
  Lean.Json.mkObj [
    ("evidence", Lean.toJson (worlds c)),
    ("probes", Lean.toJson ps),
    ("pool", Lean.toJson pool),
    ("leaks", Lean.toJson ((leaks ps).map (·.index))),
    ("repairs", Lean.toJson solutions),
    ("witnesses", Lean.toJson (solutions.map fun cs => cs.map (omission ps cs)))]

-- Empty or all-negative samples cannot certify a repair. Distinguish an
-- insufficient vocabulary from a policy that needs no more checks.
def positive : Probe Nat := ⟨0, true, true, [1, 2]⟩
def negative : Probe Nat := ⟨1, true, false, []⟩
def denied : Probe Nat := ⟨2, false, true, [1, 2]⟩
example : repairs [] [1] = [] := by decide +kernel
example : repairs [negative] [1] = [] := by decide +kernel
example : repairs [positive, negative] [3] = [] := by decide +kernel
example : repairs [positive, denied] [1, 2] = [[]] := by decide +kernel
example : repairs [positive, negative] [1, 2, 3] = [[2], [1]] := by decide +kernel
example : (trial [positive, denied]).findGap.isSome = false := by decide +kernel
example : repairs (rows research true) [leftPresent, rightPresent, leftValue, rightValue] = [] :=
  by decide +kernel

end ClaimExamples
