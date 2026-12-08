import Lean.Data.Json
set_option warningAsError true

namespace AssuranceRuntime.ArtifactObservation
open Lean

structure Key where
  job : String
  name : String
  deriving DecidableEq, FromJson, ToJson

structure Binding where
  key : Key
  digest : String
  deriving DecidableEq, FromJson, ToJson

/-- The collector obtains the expectation and observed bytes independently.
    A completion identifies the job that advertised the requested file. -/
structure Evidence where
  requested : Key
  completion : Option String
  manifest : Option Binding
  readDigest : Option String
  deriving FromJson, ToJson

inductive Verdict where
  | matched | mismatch | indeterminate
  deriving DecidableEq, Repr

def evaluate (e : Evidence) : Verdict :=
  match e.completion, e.manifest, e.readDigest with
  | some job, some binding, some actual =>
    if binding.key ≠ e.requested then .indeterminate
    else if job = e.requested.job ∧ actual = binding.digest then .matched
    else .mismatch
  | _, _, _ => .indeterminate

/-- A witness must refer to this job and file, and to independently observed bytes. -/
def Matches (e : Evidence) : Prop :=
  ∃ digest, e.completion = some e.requested.job ∧
    e.manifest = some ⟨e.requested, digest⟩ ∧ e.readDigest = some digest

/-- A contradiction requires a comparable completion, expectation and read. -/
def Conflicts (e : Evidence) : Prop :=
  ∃ job expected actual, e.completion = some job ∧
    e.manifest = some ⟨e.requested, expected⟩ ∧ e.readDigest = some actual ∧
    (job ≠ e.requested.job ∨ actual ≠ expected)

theorem matched_iff (e : Evidence) : evaluate e = .matched ↔ Matches e := by
  rcases e with ⟨key, job, binding, actual⟩
  rcases job with _ | job <;> rcases binding with _ | ⟨bound, expected⟩ <;>
    rcases actual with _ | actual <;> simp [evaluate, Matches]
  by_cases hk : bound = key <;> by_cases hj : job = key.job <;>
    by_cases hd : actual = expected <;> simp_all <;> exact Ne.symm hd

theorem mismatch_iff (e : Evidence) : evaluate e = .mismatch ↔ Conflicts e := by
  rcases e with ⟨key, job, binding, actual⟩
  rcases job with _ | job <;> rcases binding with _ | ⟨bound, expected⟩ <;>
    rcases actual with _ | actual <;> simp [evaluate, Conflicts]
  by_cases hk : bound = key <;> by_cases hj : job = key.job <;>
    by_cases hd : actual = expected <;> simp_all

theorem indeterminate_iff (e : Evidence) :
    evaluate e = .indeterminate ↔ ¬ Matches e ∧ ¬ Conflicts e := by
  rw [← matched_iff, ← mismatch_iff]
  cases evaluate e <;> simp

end AssuranceRuntime.ArtifactObservation
