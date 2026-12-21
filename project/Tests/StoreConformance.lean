import Tests.ConcurrentAdequacy

set_option warningAsError true
open ClaimExamples ConcurrentReview Assurance.EvidenceCandidates

namespace StoreConformance

/-- The store keeps the issuing reviewer and the original revision even
after reopening. Opaque tokens are represented by their bound copies. -/
structure Row where
  phase : Temporal.Phase
  revision : Nat
  tick : Nat
  left : Option (Nat × Nat)
  right : Option (Nat × Nat)
  alice : Option Nat
  bob : Option Nat
  receipt : Option (Actor × Nat)
  deriving DecidableEq

def pack (m : Model) (receipt : Option (Actor × Nat)) : Row :=
  let pair := fun r : Record => (r.key, r.value)
  ⟨m.phase, m.revision, m.data.time, m.data.evidence.left.map pair, m.data.evidence.right.map pair,
   m.localCopy .alice, m.localCopy .bob, receipt⟩

def start (c : Claim) := pack (initial c) none

/-- Only the first successful commit may add a receipt. Keep its exact
issuer and revision across every later transition. Reject a stale write at
the step where it happens, even if the next operation would mask it. -/
def next (c : Claim) (m : Model) (previous : Option (Actor × Nat)) (op : Op) :
    Option (Model × Option (Actor × Nat)) := do
  let t ← step c selected m op
  guard (!bad c t)
  let receipt ← if t.writes = m.writes then some previous else
    match op with
    | .commit a => some (some (a, m.revision))
    | _ => none
  return (t, receipt)

abbrev Edge := Row × Op × Row

/-- Only the operations come from the store. Run the model forward from
its own initial state and compare both sides of each committed transition. -/
def follows (c : Claim) (m : Model) (issued : Option (Actor × Nat)) : List Edge → Bool
  | [] => true
  | (before, op, after) :: rest =>
    decide (before = pack m issued) &&
      (next c m issued op).any fun (t, receipt) =>
        decide (after = pack t receipt) && follows c t receipt rest

def conforms (c : Claim) (edges : List Edge) := follows c (initial c) none edges

def operations (es : List Edge) := es.map fun e => e.2.1

-- An altered value, missing receipt or premature write must never pass.
example : conforms research [(start research, .commit .alice,
    {start research with phase := .approved})] = false := by decide +kernel

example : conforms priorUse [(start priorUse, .read .alice,
    {start priorUse with alice := some 0, right := some (1, 41)})] = false := by decide +kernel

example : conforms research [
    (start research, .read .alice, {start research with alice := some 0}),
    ({start research with alice := some 0}, .commit .alice,
      {start research with phase := .approved})] = false := by decide +kernel

end StoreConformance
