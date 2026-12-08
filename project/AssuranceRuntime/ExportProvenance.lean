import AssuranceLean.Language
import AssuranceRuntime.ArtifactObservation

namespace AssuranceRuntime.ExportProvenance
open Lean ArtifactObservation

structure Subject where
  tenant : String
  policy : String
  job : String
  name : String
  deriving DecidableEq, FromJson, ToJson

/-- The host admits a manifest only after authenticating the producer signature. -/
structure ProducerBinding where
  subject : Subject
  sha256 : String
  deriving FromJson, ToJson

structure Input where
  requested : Subject
  producer : Option ProducerBinding
  completion : Option String
  readDigest : Option String
  deriving FromJson, ToJson

def trustedDigest (requested : Subject) (p : Option ProducerBinding) : Option String :=
  p.bind fun b => if b.subject = requested then some b.sha256 else none

def evidence (requested : Subject) (p : Option ProducerBinding)
    (completion readDigest : Option String) : Evidence :=
  let key : Key := ⟨requested.job, requested.name⟩
  ⟨key, completion, (trustedDigest requested p).map (fun d => ⟨key, d⟩), readDigest⟩

def toEvidence (i : Input) := evidence i.requested i.producer i.completion i.readDigest

assurance_evidence Export where
  input := Input
  expected_type := Subject × Option ProducerBinding
  observed_type := Option String × Option String
  expected := fun i => (i.requested, i.producer)
  observed := fun i => (i.completion, i.readDigest)
  classify := fun p o => evaluate (evidence p.1 p.2 o.1 o.2)
  match_rule := fun i => Matches (toEvidence i)
  conflicts := fun i => Conflicts (toEvidence i)
  host := "Pin the producer key independently, authenticate the manifest, and hash a fresh read from the requested consumer endpoint."

assurance_discharge Export.MatchRule proof (fun i => matched_iff (toEvidence i))
assurance_discharge Export.ConflictRule proof (fun i => mismatch_iff (toEvidence i))
assurance_establish Export

theorem matched_iff_bound_bytes (i : Input) :
    Export.evaluate i = .matched ↔ ∃ b, i.producer = some b ∧ b.subject = i.requested ∧
      i.completion = some i.requested.job ∧ i.readDigest = some b.sha256 := by
  rw [(Export.checked i).1]
  change Matches (toEvidence i) ↔ _
  cases hp : i.producer with
  | none => simp [Matches, toEvidence, evidence, hp, trustedDigest]
  | some b =>
    by_cases same : b.subject = i.requested <;>
      simp [Matches, toEvidence, evidence, hp, trustedDigest, same]

theorem missing_binding (s : Subject) (done bytes : Option String) :
    Export.evaluate ⟨s, none, done, bytes⟩ = .indeterminate := by
  cases done <;> rfl

theorem wrong_subject (s : Subject) (b : ProducerBinding) (different : b.subject ≠ s)
    (done bytes : Option String) :
    Export.evaluate ⟨s, some b, done, bytes⟩ = .indeterminate := by
  cases done <;> simp [Assurance.Observation.evaluate, Export, evidence, trustedDigest,
    ArtifactObservation.evaluate, different]

end AssuranceRuntime.ExportProvenance
