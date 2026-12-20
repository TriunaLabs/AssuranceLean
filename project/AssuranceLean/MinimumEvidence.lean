import AssuranceLean.Resolution

set_option warningAsError true

namespace Assurance.Revalidation.MinimumEvidence

/-- Enumerate each subset in catalogue order. The catalogue has distinct entries. -/
def subsets {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs =>
    let rest := subsets xs
    rest ++ rest.map (x :: ·)

theorem mem_subsets {α : Type} (xs pool : List α) :
    xs ∈ subsets pool ↔ xs.Sublist pool := by
  induction pool generalizing xs with
  | nil => simp [subsets]
  | cons x pool ih =>
    simp only [subsets, List.mem_append, List.mem_map, ih, List.sublist_cons_iff]
    grind

/-- Keep every cardinality minimum. An empty answer means infeasible, [[]] means no additions. -/
def minima {α : Type} (pool : List α) (ok : List α → Bool) : List (List α) :=
  let valid := (subsets pool).filter ok
  let least := (valid.map List.length).min?
  valid.filter fun xs => decide (least = some xs.length)

theorem mem_minima {α : Type} (pool : List α) (ok : List α → Bool) (xs : List α) :
    xs ∈ minima pool ok ↔ xs.Sublist pool ∧ ok xs = true ∧
      ∀ ys, ys.Sublist pool → ok ys = true → xs.length ≤ ys.length := by
  simp only [minima, List.mem_filter, decide_eq_true_eq, List.min?_eq_some_iff,
    List.mem_map, mem_subsets]
  constructor
  · rintro ⟨⟨sub, valid⟩, _, least⟩
    exact ⟨sub, valid, fun ys h v => least _ ⟨ys, ⟨h, v⟩, rfl⟩⟩
  · rintro ⟨sub, valid, least⟩
    refine ⟨⟨sub, valid⟩, ⟨xs, ⟨sub, valid⟩, rfl⟩, ?_⟩
    rintro _ ⟨ys, ⟨h, v⟩, rfl⟩
    exact least ys h v

theorem none_iff {α : Type} (pool : List α) (ok : List α → Bool) :
    minima pool ok = [] ↔ ∀ xs, xs.Sublist pool → ok xs = false := by
  constructor
  · intro empty xs sub
    cases valid : ok xs
    · rfl
    let sizes := ((subsets pool).filter ok).map List.length
    have mem : xs.length ∈ sizes :=
      List.mem_map.mpr ⟨xs, List.mem_filter.mpr ⟨(mem_subsets xs pool).mpr sub, valid⟩, rfl⟩
    have ne : sizes ≠ [] := List.ne_nil_of_mem mem
    have eq : sizes.min? = some (sizes.min ne) := List.min?_eq_some_min ne
    obtain ⟨ys, good, len⟩ := List.mem_map.mp (List.min?_mem eq)
    have hit : ys ∈ minima pool ok :=
      List.mem_filter.mpr ⟨good, decide_eq_true (eq.trans (congrArg some len.symm))⟩
    simp [empty] at hit
  · intro h
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro xs hit
    obtain ⟨sub, valid, _⟩ := (mem_minima pool ok xs).mp hit
    simp [h xs sub] at valid

structure Goal where
  name : String
  needs : List String
  opened : Nat
  original : List (List Pin)
  remedy : List (List Pin)
  deriving Lean.FromJson

structure Problem where
  cutoff : Nat
  atTime : Nat
  facts : List Fact
  goals : List Goal
  deriving Lean.FromJson

/-- Each unused pin is one possible new, valid support record. Existing revisions are immutable. -/
def candidates (p : Problem) : List Pin :=
  let pins := p.goals.flatMap fun g => (g.original ++ g.remedy).flatten
  pins.eraseDups.filter fun pin =>
    !(visible pin p.cutoff p.facts).any (fun f => decide (f.kind = .support))

def inOrder (seen : List String) : List Goal → Bool
  | [] => true
  | g :: gs => !seen.contains g.name && g.needs.all seen.contains && inOrder (g.name :: seen) gs

/-- Model the evidence side only. The reviewer must still sign each case in order. -/
def sufficient (p : Problem) (added : List Pin) : Bool :=
  let newFacts := (added.zipIdx (p.cutoff + 1)).map fun (pin, seq) =>
    Fact.mk pin seq .support p.atTime (p.atTime + 1)
  !p.goals.isEmpty && inOrder [] p.goals && p.goals.all fun g =>
    Resolution.eligible ⟨g.opened, p.cutoff + added.length, p.atTime, p.facts ++ newFacts,
                         g.original, g.remedy, [], false⟩

def solve (p : Problem) := minima (candidates p) (sufficient p)

end Assurance.Revalidation.MinimumEvidence
