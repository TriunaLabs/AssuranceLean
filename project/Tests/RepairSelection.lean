import AssuranceLean.RepairSelection
import Tests.UniversalRepair

set_option warningAsError true
open Assurance UniversalReview SemanticReview RepairReview ClaimExamples

namespace ReviewSelection

/-- Stress a possible extension: a new review ticket can be pending while
the old receipt survives. Penalize a second write in that state. -/
def duplicate : Implementation → Bool
  | .sql q => q.writes 1 1 .pending true
  | .log p => allows p 1 (some 1) .pending true

/-- Fields consulted by explicit guards. SQL already has a uniqueness
constraint, so preserving a conflicting receipt adds no extra query. -/
def fields : Implementation → List Bool
  | .sql q => [q.joinCurrent || has q .current || has q .initial || q.ceiling.isSome,
      has q .pending || has q .unapproved, has q .unspent]
  | .log p => [p.vetoes.contains .moved || p.vetoes.contains .later,
      p.vetoes.contains .approved || p.vetoes.contains .reopened, p.vetoes.contains .spent]

def added (src dst : Implementation) :=
  ((fields src).zip (fields dst)).countP fun (before, after) => !before && after

/-- A deterministic work estimate: count tests up to the first veto in
expression order. A receipt subquery also incurs a lookup. This models
guard work only. SQLite may reorder its actual execution. -/
def cost : List (Bool × Nat) → Nat
  | [] => 0
  | (veto, n) :: rest => n + if veto then 0 else cost rest

structure Probe where
  same : Bool
  phase : Phase
  spent : Bool

def workload : List Probe :=
  [⟨true, .pending, false⟩, ⟨false, .pending, false⟩,
   ⟨true, .approved, true⟩, ⟨false, .reopened, false⟩]

/-- Each probe has a ticket and the current epoch is one. -/
def work (t : Probe) : Implementation → Nat
  | .sql q =>
    let guards := q.filters.map fun
      | .unspent => (t.spent, 2)
      | .pending => (t.phase != .pending, 1)
      | .unapproved => (t.phase == .approved, 1)
      | .current => (!t.same, 1)
      | .initial => (true, 1)
    cost ((if q.joinCurrent then [(!t.same, 1)] else []) ++ guards ++
      (match q.ceiling with | some n => [(decide (1 > n), 1)] | none => []) ++
      [(q.preserve && t.spent, 1)])
  | .log p =>
    cost (p.vetoes.map fun
      | .moved => (!t.same, 1)
      | .later => (true, 1)
      | .spent => (t.spent, 1)
      | .approved => (t.phase == .approved, 1)
      | .reopened => (t.phase == .reopened, 1))

/-- Prefer fewer WHERE guards and conflict-update assignments, or fewer
event vetoes. Keep join relationships in the JOIN if other costs tie. -/
def complexity : Implementation → Nat
  | .sql q => q.filters.length + (if q.preserve then 0 else 2)
  | .log p => p.vetoes.length

def penalty (src : Implementation) (edits : List Edit) : List Nat :=
  let dst := repair src edits
  [(duplicate dst).toNat, added src dst, (workload.map (work · dst)).sum, complexity dst]

structure Choice where
  edits : List Edit
  target : Target
  scores : List (List Nat)

def checked (src : Implementation) (r : Result) (c : Choice) : Bool :=
  RepairSelection.check r.plan (penalty src) c.edits &&
    decide (c.target = render (repair src c.edits)) &&
    decide (c.scores = r.plan.winners.map (penalty src))

def selected (a : Claim) (src : Implementation) (r : Result) (c : Choice) : Prop :=
  RepairSelection.Best (space src) (correct a ∘ repair src) r.plan (penalty src) c.edits ∧
    c.target = render (repair src c.edits) ∧ c.scores = r.plan.winners.map (penalty src)

theorem batch (a : Claim) (sources : List Implementation) (results : List Result) (choices : List Choice)
    (prior : sources.length = results.length ∧ ∀ x ∈ sources.zip results, optimal a x.1 x.2)
    (size : sources.length = choices.length)
    (ok : ((sources.zip results).zip choices).all
      (fun x => checked x.1.1 x.1.2 x.2) = true) :
    sources.length = choices.length ∧
      ∀ x ∈ (sources.zip results).zip choices, selected a x.1.1 x.1.2 x.2 := by
  refine ⟨size, ?_⟩
  rintro ⟨⟨src, r⟩, c⟩ mem
  have h : checked src r c = true := List.all_eq_true.mp ok _ mem
  have old : optimal a src r := prior.2 _ (List.of_mem_zip mem).1
  simp only [checked, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨RepairSelection.best old.1 h.1.1, h.1.2, h.2⟩

namespace Regression

def src := RepairReview.Regression.broken
def both := RepairReview.Regression.make 1 [[.approved], [.spent]]
def pick (e : Edit) : Choice :=
  ⟨[e], render (repair src [e]), both.plan.winners.map (penalty src)⟩

example : checked src both (pick .spent) = true := by decide +kernel
example : checked src both (pick .approved) = false := by decide +kernel
example : checked src both (pick .atomic) = false := by decide +kernel
example : checked src both {pick .spent with target := render src} = false := by decide +kernel
example : checked src both {pick .spent with scores := []} = false := by decide +kernel
example : RepairSelection.check both.plan (fun _ => [0]) [.approved] = true := by decide +kernel
example : RepairSelection.check both.plan (fun _ => [0]) [.spent] = false := by decide +kernel

end Regression
end ReviewSelection
