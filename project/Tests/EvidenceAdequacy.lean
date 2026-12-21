import AssuranceLean.EvidenceCandidates

set_option warningAsError true
set_option maxHeartbeats 2000000
open Assurance.EvidenceAdequacy Assurance.EvidenceCandidates

namespace ClaimExamples

/-- Research joins a cohort manifest to an independent count by run ID.
Prior use joins a commercial transaction to an independently observed feature
effect by transaction ID. The subject of the signed review stays fixed. -/
structure Evidence where
  left : Option Record
  right : Option Record
  deriving Lean.ToJson, Repr

structure Claim where
  schema : List Source
  first : Term
  second : Term
  other : Nat × Nat

def Claim.terms (c : Claim) := [c.first, c.second]
def Claim.expected (c : Claim) := (c.first.expected, c.second.expected)

-- Cohort 1 (patients), count 12. Cohort 2 is pooled.
def research : Claim :=
  ⟨[⟨"Cohort manifest", "cohort", "run"⟩, ⟨"Independent count", "count", "run"⟩],
   ⟨"cohort", 1, "rerun"⟩, ⟨"count", 12, "rerun"⟩, (2, 13)⟩
-- Operation 8, observed effect on build 42.
def priorUse : Claim :=
  ⟨[⟨"Commercial record", "operation", "transaction"⟩,
    ⟨"Independent effect record", "build", "transaction"⟩],
   ⟨"operation", 8, "purchase"⟩, ⟨"build", 42, "purchase"⟩, (9, 41)⟩

/-- Independent meaning of a claim. A missing join has no result. -/
def joined (e : Evidence) : Option (Nat × Nat) :=
  match e.left, e.right with
  | some a, some b => if a.key = b.key then some (a.value, b.value) else none
  | _, _ => none

def pool (c : Claim) := (generate c.schema c.terms).toOption.getD []

def probe (c : Claim) (approved : Bool) (e : Evidence) (i : Nat) : Probe Atom :=
  ⟨i, approved, joined e == some c.expected, (pool c).filter (Atom.holds [e.left, e.right])⟩

def records (good other : Nat) : List (Option Record) :=
  [some ⟨1, good⟩, some ⟨1, other⟩, some ⟨2, good⟩, some ⟨2, other⟩, none]

def worlds (c : Claim) : List Evidence :=
  (records c.expected.1 c.other.1).flatMap fun a =>
    (records c.expected.2 c.other.2).map fun b => ⟨a,b⟩

def rows (c : Claim) (approved : Bool) :=
  if (pool c).isEmpty || c.schema.length != 2 then [] else
  (worlds c).zipIdx.map fun (e, i) => probe c approved e i

def report (c : Claim) (approved : Bool) : Lean.Json :=
  let ps := rows c approved
  let solutions := repairs ps (pool c)
  Lean.Json.mkObj [
    ("schema", Lean.toJson c.schema),
    ("terms", Lean.toJson c.terms),
    ("evidence", Lean.toJson (worlds c)),
    ("probes", Lean.toJson ps),
    ("pool", Lean.toJson (pool c)),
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

-- Removing the shared variable destroys the join candidate. The independent
-- oracle still asks about one run, so no subset can repair that omission.
def detached := { research with second := { research.second with event := "another" } }
example : (pool detached).length = 4 := by decide +kernel
example : repairs (rows detached true) (pool detached) = [] := by decide +kernel

-- The general generator also handles a third, reordered source. The two
-- different key spaces are never compared merely because IDs are numeric.
def three : List Source := [⟨"B", "count", "run"⟩, ⟨"C", "method", "run"⟩, ⟨"A", "cohort", "run"⟩]
example : (generate three (research.terms ++ [⟨"method", 7, "rerun"⟩])).toOption =
    some [.present 2, .valueIs 2 1, .present 0, .valueIs 0 12, .present 1, .valueIs 1 7,
          .sameEvent 0 2, .sameEvent 0 1, .sameEvent 1 2] := by decide +kernel
example : (generate three [⟨"count", 99, "r"⟩]).toOption = some [.present 0, .valueIs 0 99] :=
  by decide +kernel
example : (generate (research.schema ++ priorUse.schema)
    [research.first, ⟨"build", 42, "rerun"⟩]).toOption = none := by decide +kernel
example : (generate (research.schema ++ [⟨"Copy", "count", "run"⟩]) research.terms).toOption =
    none := by decide +kernel
example : (generate [] research.terms).toOption = none := by decide +kernel
example : (generate research.schema []).toOption = none := by decide +kernel
example : (evaluate research.schema research.terms [none]).toOption = none := by decide +kernel
example : (evaluate research.schema research.terms [none, none]).toOption = some [] :=
  by decide +kernel

end ClaimExamples
