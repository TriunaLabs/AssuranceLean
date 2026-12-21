import AssuranceLean.EvidenceAdequacy

set_option warningAsError true

namespace Assurance.EvidenceCandidates

/-- One observation per source. Key spaces are local to a subject and snapshot. -/
structure Source where
  name : String
  measure : String
  keySpace : String
  deriving Lean.ToJson

/-- A claim about a measured quantity at an event. Repeated event variables
refer to one event. Distinct variables impose no relationship. -/
structure Term where
  measure : String
  expected : Nat
  event : String
  deriving Lean.ToJson

structure Record where
  key : Nat
  value : Nat
  deriving Lean.ToJson, Repr

/-- Positions refer to the supplied ordered evidence schema, never to probe IDs. -/
inductive Atom where
  | present (slot : Nat)
  | valueIs (slot expected : Nat)
  | sameEvent (first second : Nat)
  deriving DecidableEq, Repr, Lean.ToJson

def Atom.holds (data : List (Option Record)) : Atom → Bool
  | .present i => (data.getD i none).isSome
  | .valueIs i n => (data.getD i none).any (·.value == n)
  | .sameEvent i j => (data.getD i none).any fun a =>
      (data.getD j none).any fun b => a.key == b.key

private structure Binding where
  term : Term
  slot : Nat
  space : String

private def resolve (schema : List Source) (term : Term) : Except String Binding := do
  if term.measure.isEmpty || term.event.isEmpty then throw "empty measure or event"
  match schema.zipIdx.filter (fun (s, _) => s.measure == term.measure) with
  | [(s, i)] =>
    if s.keySpace.isEmpty then throw s!"missing key space for {s.name}"
    return ⟨term, i, s.keySpace⟩
  | [] => throw s!"no evidence for {term.measure}"
  | _ => throw s!"ambiguous evidence for {term.measure}"

/-- Generate unary checks from claim literals, and every pairwise join
induced by a shared variable. Never compare keys from unrelated spaces. -/
def generate (schema : List Source) (claim : List Term) : Except String (List Atom) := do
  if claim.isEmpty then throw "empty claim"
  if schema.any (·.name.isEmpty) || !(schema.map (·.name)).Nodup then
    throw "missing or duplicate source name"
  if !(claim.map (·.measure)).Nodup then throw "repeated measure in single-record claim"
  let bs ← claim.mapM (resolve schema)
  let mut atoms := bs.flatMap fun b => [Atom.present b.slot, .valueIs b.slot b.term.expected]
  for a in bs do
    for b in bs do
      if a.slot < b.slot && a.term.event == b.term.event then
        if a.space != b.space then throw s!"incompatible keys for {a.term.event}"
        atoms := atoms ++ [.sameEvent a.slot b.slot]
  return atoms

/-- An empty/malformed binding cannot certify an empty repair. -/
def evaluate (schema : List Source) (claim : List Term) (data : List (Option Record)) :
    Except String (List Atom) := do
  if data.length != schema.length then throw "record layout differs from schema"
  let atoms ← generate schema claim
  return atoms.filter (Atom.holds data)

end Assurance.EvidenceCandidates
