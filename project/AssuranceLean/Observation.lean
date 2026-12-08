import Lean.Data.Json
set_option warningAsError true

-- Keep the observer's original public constructor names.
namespace AssuranceRuntime.ArtifactObservation
inductive Verdict where
  | matched | mismatch | indeterminate
  deriving DecidableEq, Repr
end AssuranceRuntime.ArtifactObservation

namespace Assurance
open AssuranceRuntime.ArtifactObservation (Verdict)

/-- The evaluator receives only the declared expected and observed projections. -/
structure Observation (Input Expected Observed : Type) where
  expected : Input → Expected
  observed : Input → Observed
  classify : Expected → Observed → Verdict
  isMatch : Input → Prop
  conflicts : Input → Prop

namespace Observation
variable {I E O : Type} (s : Observation I E O)
def evaluate (i : I) := s.classify (s.expected i) (s.observed i)
def MatchRule := ∀ i, s.evaluate i = .matched ↔ s.isMatch i
def ConflictRule := ∀ i, s.evaluate i = .mismatch ↔ s.conflicts i
def Complete := ∀ i, (s.evaluate i = .matched ↔ s.isMatch i) ∧
    (s.evaluate i = .mismatch ↔ s.conflicts i) ∧
    (s.evaluate i = .indeterminate ↔ ¬ s.isMatch i ∧ ¬ s.conflicts i)

theorem derive (hm : s.MatchRule) (hc : s.ConflictRule) : s.Complete := by
  intro i
  refine ⟨hm i, hc i, ?_⟩
  rw [← hm i, ← hc i]
  cases s.evaluate i <;> simp
end Observation

end Assurance
