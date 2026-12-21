import AssuranceLean.MinimumEvidence

set_option warningAsError true

namespace Assurance

/-- A finite event alphabet with partial, deterministic transitions.
A disabled operation has no successor. States need not be finite. -/
structure StateGraph (S E : Type) where
  initial : S
  events : List E
  step : S → E → Option S

namespace StateGraph
variable {S E : Type} (g : StateGraph S E)

def replayFrom (s : S) : List E → Option S
  | [] => some s
  | e :: rest => (g.step s e).bind fun next => replayFrom next rest

def replay := g.replayFrom g.initial

/-- Enumerate the valid histories of exactly n steps, retaining different
orders even when they lead to the same state. -/
def layer (s : S) : Nat → List (List E × S)
  | 0 => [([], s)]
  | n + 1 => g.events.flatMap fun e =>
      (g.step s e).toList.flatMap fun t =>
        (layer t n).map fun (es, u) => (e :: es, u)

theorem mem_layer (s : S) (n : Nat) (es : List E) (u : S) :
    (es, u) ∈ g.layer s n ↔
    es.length = n ∧ (∀ e ∈ es, e ∈ g.events) ∧ g.replayFrom s es = some u := by
  induction n generalizing s es with
  | zero => cases es <;> simp [layer, replayFrom, eq_comm]
  | succ n ih =>
    simp only [layer, List.mem_flatMap, List.mem_map, Prod.exists, Prod.mk.injEq]
    cases es with
    | nil => simp
    | cons a as =>
      cases h : g.step s a <;> simp [replayFrom, h] <;> grind

def failures (bad : S → Bool) (n : Nat) : List (List E) :=
  ((g.layer g.initial n).filter fun p => bad p.2).map Prod.fst

theorem mem_failures (bad : S → Bool) (n : Nat) (es : List E) :
    es ∈ g.failures bad n ↔ es.length = n ∧ (∀ e ∈ es, e ∈ g.events) ∧
      ∃ u, g.replay es = some u ∧ bad u = true := by
  simp only [failures, List.mem_map, Prod.exists, List.mem_filter, mem_layer, replay]
  grind

/-- The first nonempty layer contains all shortest counterexamples.
An empty result is bounded by the caller's depth and alphabet. -/
def shortest (bad : S → Bool) (limit : Nat) : List (List E) :=
  ((List.range (limit + 1)).findSome? fun n =>
    let hits := g.failures bad n
    if hits.isEmpty then none else some hits).getD []

/-- Fit monitoring rules to discovered histories. Invalidating a bad history
is allowed. Disabling a valid positive control is not. An empty answer means
unresolved, including when the search found no positive or negative examples. -/
def minimalRepairs {α : Type} (build : List α → StateGraph S E) (rules : List α)
    (good bad : S → Bool) (limit : Nat) : List (List α) :=
  let positive := g.shortest good limit
  let negative := g.shortest bad limit
  Revalidation.MinimumEvidence.minima rules fun chosen =>
    let repaired := build chosen
    !positive.isEmpty && !negative.isEmpty &&
      negative.all (fun es => !((repaired.replay es).any bad)) &&
      positive.all (fun es => (repaired.replay es).any good)

/-- Include the initial state and the result of each successive prefix.
Once an event is disabled all remaining entries are none. -/
def trace (es : List E) : List (Option S) :=
  es.scanl (fun state e => state.bind fun s => g.step s e) (some g.initial)

/-- Induction over successful operations covers every length, even operations
omitted from the search alphabet. -/
theorem invariant (P : S → Prop) (start : P g.initial)
    (preserve : ∀ s e t, P s → g.step s e = some t → P t)
    (es : List E) (u : S) (ok : g.replay es = some u) : P u := by
  suffices ∀ s, P s → g.replayFrom s es = some u → P u from this _ start ok
  clear ok
  induction es with
  | nil => simp [replayFrom]; grind
  | cons e es ih =>
    intro s hs h
    cases he : g.step s e with
    | none => simp [replayFrom, he] at h
    | some t =>
      apply ih t (preserve s e t hs he)
      simpa [replayFrom, he] using h

end StateGraph
end Assurance
