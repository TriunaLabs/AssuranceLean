import AssuranceLean.Transfer
import Tests.StructuralRepairs

set_option warningAsError true
open Assurance Assurance.Knowledge Assurance.Revalidation
open StructuralRepairs StoreConformance ClaimExamples

namespace KnowledgeTransfer

abbrev SQL := String × String

def entry (profile : String) (t : Trial) : Entry SQL :=
  ⟨"synthetic", profile, "joined-review-v1", t.sql, match t.rejection with
    | some r => .counterexample r.schedule r.step
    | none => .bounded TransactionAlternatives.suite.length 8⟩

/-- A correspondence between roles, never an assertion that a cohort is a
commercial transaction. Keep event IDs and the entire review state intact. -/
def remap (a b : Claim) (r : Row) : Option Row := do
  let change (x : Option (Nat × Nat)) (good alt good' alt' : Nat) : Option (Option (Nat × Nat)) :=
    match x with
    | none => some none
    | some (id, v) =>
      if v == good then some (some (id, good'))
      else if v == alt then some (some (id, alt')) else none
  let l ← change r.left a.expected.1 a.other.1 b.expected.1 b.other.1
  let h ← change r.right a.expected.2 a.other.2 b.expected.2 b.other.2
  return {r with left := l, right := h}

def sameTrace (a b : Claim) (u v : List Edge) : Bool :=
  u.length == v.length && (u.zip v).all fun ((x, op, y), (x', op', y')) =>
    decide (op = op' ∧ remap a b x = some x' ∧ remap a b y = some y')

def relates (a b : Claim) (src dst : Trial) : Bool :=
  match src.rejection, dst.rejection with
  | some x, some y => sameTrace a b x.edges y.edges
  | none, none => true -- each side also needs its own full evidence theorem
  | _, _ => false

def needsPublication (t : Trial) : Bool :=
  match t.rejection with
  | none => true
  | some r => r.edges.any fun e => decide (e.2.1 = .publish .republish)

/-- Local IDs need not agree. Require an exact bijection between the
observed catalogs and check both scoped readings of every match. -/
abbrev Link := Nat × Nat × Bool

def verified (src dst : List Trial) (links : List Link) : Bool :=
  links.length == src.length && links.length == dst.length &&
    links.map Prod.fst == List.range src.length &&
    (List.range dst.length).all (links.map (·.2.1)).contains &&
    links.all fun (i, j, extra) =>
      src[i]?.any fun x => dst[j]?.any fun y =>
        let left := entry "research" x
        let right := entry "prior-use" y
        extra == needsPublication x && extra == needsPublication y &&
          Transfer.compatible left right (relates research priorUse x y) &&
          Transfer.compatible right left (relates priorUse research y x)

/-- Reuse a repair only if the source, exact edits, resulting SQL and
minimum cost agree with the destination's own checked search. -/
def repairs (cases : List Search) :=
  cases.flatMap fun s => s.winners.map fun ids =>
    let edits := ids.filterMap fun i => s.edits[i]?
    (render s.program, s.cost, edits.map (fun e => (e.site, e.fragment)),
      render (edits.foldl applyEdit s.program))

/-- Each group shares an exact set of evidence pins. A rejected trace that
never republishes has no dependency on the same-value publication adapter. -/
def dependencies (shared source adapter publication : Pin) (extra : Bool) :=
  [shared, source, adapter] ++ if extra then [publication] else []

def agree (pins : List Pin) (timeline : List (Snapshot × Bool × Bool)) : Bool :=
  timeline.zipIdx.all fun ((s, active, touched), i) =>
    let prev := if i == 0 then s else ((timeline.getD (i-1) (s, false, false)).1)
    (i == 0 || Transfer.affected prev s pins) == touched &&
      Transfer.refresh prev s pins == active && current s pins == active

def demo : Entry Nat := ⟨"w", "research", "joined", 3, .counterexample 683 4⟩
example : (Transfer.discover [demo] {demo with profile := "prior-use"}).map Entry.key = [3] := by decide +kernel
example : Transfer.matchesKey demo {demo with profile := "x", workspace := "v"} = false := by decide +kernel
example : Transfer.matchesKey demo {demo with profile := "x", contract := "other"} = false := by decide +kernel
example : Transfer.compatible demo {demo with profile := "x", finding := .bounded 696 8} true = false := by decide +kernel
example : Transfer.compatible demo {demo with profile := "x"} false = false := by decide +kernel

end KnowledgeTransfer
