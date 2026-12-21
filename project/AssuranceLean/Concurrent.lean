import AssuranceLean.StateGraph

set_option warningAsError true

namespace Assurance.StateGraph.Concurrent

variable {E S : Type}

/-- A legal merge preserves the order of both input programs. -/
inductive Merge : List E → List E → List E → Prop
  | nil : Merge [] [] []
  | left {a xs ys zs} : Merge xs ys zs → Merge (a :: xs) ys (a :: zs)
  | right {a xs ys zs} : Merge xs ys zs → Merge xs (a :: ys) (a :: zs)

def interleave : List E → List E → List (List E)
  | [], ys => [ys]
  | xs, [] => [xs]
  | a :: xs, b :: ys =>
    (interleave xs (b :: ys)).map (a :: ·) ++
    (interleave (a :: xs) ys).map (b :: ·)
termination_by xs ys => xs.length + ys.length

theorem mem_interleave (xs ys zs : List E) :
    zs ∈ interleave xs ys ↔ Merge xs ys zs := by
  constructor
  · induction xs, ys using interleave.induct generalizing zs with
    | case1 ys =>
      simp [interleave]
      rintro rfl
      induction zs with
      | nil => exact .nil
      | cons _ _ ih => exact .right ih
    | case2 xs h =>
      simp [interleave]
      rintro rfl
      clear h
      induction zs with
      | nil => exact .nil
      | cons _ _ ih => exact .left ih
    | case3 a xs b ys ih₁ ih₂ =>
      simp only [interleave, List.mem_append, List.mem_map]
      rintro (⟨_, h, rfl⟩ | ⟨_, h, rfl⟩)
      · exact .left (ih₁ _ h)
      · exact .right (ih₂ _ h)
  · intro h
    induction h with
    | nil => simp [interleave]
    | @left a xs ys zs _ ih =>
      cases ys with
      | nil => cases xs <;> simp [interleave] at ih ⊢ <;> exact ih
      | cons => rw [interleave]; exact List.mem_append_left _ (List.mem_map_of_mem ih)
    | @right b xs ys zs _ ih =>
      cases xs with
      | nil => simp [interleave] at ih ⊢; exact ih
      | cons => rw [interleave]; exact List.mem_append_right _ (List.mem_map_of_mem ih)

/-- Retain all lane orderings. Tag actions by actor when identities matter. -/
def schedules : List (List E) → List (List E)
  | [] => [[]]
  | lane :: rest => (schedules rest).flatMap (interleave lane)

def Legal : List (List E) → List E → Prop
  | [], es => es = []
  | lane :: rest, es => ∃ tail, Legal rest tail ∧ Merge lane tail es

theorem mem_schedules (lanes : List (List E)) (es : List E) :
    es ∈ schedules lanes ↔ Legal lanes es := by
  induction lanes generalizing es with
  | nil => simp [schedules, Legal]
  | cons _ _ ih => simp [schedules, Legal, ih, mem_interleave]

/-- Check every prefix, including the initial state. Rejecting a history
by silently disabling an operation is not a synchronization strategy.
Model a rejected attempt as a successful transition to the rejection state. -/
def safe (g : StateGraph S E) (bad : S → Bool) (es : List E) : Bool :=
  (g.trace es).all fun s => s.any fun t => !bad t

/-- Fit against the entire workload, including histories safe under the baseline.
Controls require progress in a separate nonempty set of schedules. -/
def minima {R : Type} (build : List R → StateGraph S E) (rules : List R)
    (bad progress : S → Bool) (work controls : List (List E)) : List (List R) :=
  Revalidation.MinimumEvidence.minima rules fun rs =>
    let g := build rs
    !work.isEmpty && !controls.isEmpty && work.all (safe g bad) &&
    controls.all fun es => safe g bad es && (g.replay es).any progress

end Assurance.StateGraph.Concurrent
