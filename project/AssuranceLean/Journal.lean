import AssuranceLean.Writer
set_option warningAsError true

namespace Assurance.Deployment

/-- Rollout creation history and final slots in a single logical snapshot. -/
structure Snapshot where
  slots : Store
  events : List (String × Target)

def advance (s : Snapshot) (x : Input) : Snapshot :=
  let added := if (s.slots x.attempt).isNone then (writePlan x).creation.toList else []
  ⟨commit s.slots x, s.events ++ added⟩

def Complete (s : Snapshot) : Prop :=
  ∀ id : String, s.events.filter (fun r => r.1 == id) =
    ((s.slots id).bind Final.rollout).toList

private theorem advance_complete (s : Snapshot) (x : Input) (ok : Complete s) :
    Complete (advance s x) := by
  intro id
  simp only [advance, List.filter_append, ok id]
  by_cases same : id = x.attempt
  · subst id
    cases old : s.slots x.attempt <;> by_cases granted : evaluate x = .accept <;>
      simp [commit, writePlan, requests, old, granted]
  · have other : x.attempt ≠ id := Ne.symm same
    cases old : s.slots x.attempt <;> by_cases granted : evaluate x = .accept <;>
      simp [commit, writePlan, requests, same, other, granted]

/-- At every finite cutoff the complete journal gives exactly the optional
    rollout for each final ID, including after arbitrary duplicate deliveries. -/
theorem journal_complete (deliveries : List Input) :
    Complete (deliveries.foldl advance ⟨fun _ => none, []⟩) := by
  have extend (s : Snapshot) (h : Complete s) : Complete (deliveries.foldl advance s) := by
    induction deliveries generalizing s with
    | nil => exact h
    | cons x xs ih => exact ih _ (advance_complete s x h)
  exact extend _ (by simp [Complete])

end Assurance.Deployment

