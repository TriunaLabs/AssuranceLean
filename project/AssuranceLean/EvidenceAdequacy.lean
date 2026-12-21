import AssuranceLean.Adequacy
import AssuranceLean.MinimumEvidence

set_option warningAsError true

namespace Assurance.EvidenceAdequacy
open Revalidation.MinimumEvidence

/-- A profile evaluates the original gate, independent claim semantics and candidate
checks separately. Only the gate and the successful check IDs enter a proposed policy. -/
structure Probe (α : Type) where
  index : Nat
  review : Bool
  supported : Bool
  passes : List α
  deriving Repr, Lean.ToJson

variable {α : Type}

abbrev Policy (α : Type) := Probe α → Bool

/-- The original review is necessary. Preserve every supported approval. Whether
review alone suffices for a stronger claim is the question under investigation. -/
def contract (α : Type) : RequirementSet (Policy α) (Probe α) where
  id := "claim-release"
  revision := "1"
  members := [
    ⟨"review", "1", "Require an approved review.", fun f p => f p = true → p.review = true⟩,
    ⟨"progress", "1", "Keep supported approvals.", fun f p =>
      p.review = true → p.supported = true → f p = true⟩]
  nonempty := by simp
  uniqueIds := by change (["review", "progress"] : List String).Nodup; decide

def study (rows : List (Probe α)) : AdequacyStudy (contract α) (Probe α) Bool :=
  ⟨fun p => p ∈ rows, fun f p => f p⟩

def target (p : Probe α) := p.review && p.supported

def trial (rows : List (Probe α)) : (study rows).Trial where
  reference := ⟨Probe.review, by
    intro p rule h
    simp [contract] at h
    rcases h with rfl | rfl <;> simp <;> grind⟩
  alternatives := [⟨target, by
    intro p rule h
    simp [contract] at h
    rcases h with rfl | rfl <;> simp [target] <;> grind⟩]
  probes := rows.attach

theorem gap (rows : List (Probe α)) (found : (trial rows).findGap.isSome = true) :
    (study rows).Gap := (trial rows).gap_of_found found

def leaks (rows : List (Probe α)) :=
  rows.filter fun p => p.review && !p.supported

theorem mem_leaks (rows : List (Probe α)) (p : Probe α) :
    p ∈ leaks rows ↔ p ∈ rows ∧ p.review = true ∧ p.supported = false := by
  simp [leaks]

variable [DecidableEq α]

def guarded (checks : List α) (p : Probe α) : Bool :=
  p.review && checks.all p.passes.contains

/-- Positive controls prevent an empty search or blanket denial from counting as success. -/
def adequate (rows : List (Probe α)) (checks : List α) : Bool :=
  rows.any target && rows.all fun p => guarded checks p == target p

def repairs (rows : List (Probe α)) (pool : List α) := minima pool (adequate rows)

theorem repair_spec (rows : List (Probe α)) (pool checks : List α) :
    checks ∈ repairs rows pool ↔ checks.Sublist pool ∧
      ((∃ p ∈ rows, target p = true) ∧ ∀ p ∈ rows, guarded checks p = target p) ∧
      ∀ other, other.Sublist pool → adequate rows other = true → checks.length ≤ other.length := by
  rw [repairs, mem_minima]
  simp only [adequate, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, beq_iff_eq]

/-- Search again after retaining every selected check except one. The witness
identifies an actual passing review that would slip through without that check. -/
def omission (rows : List (Probe α)) (checks : List α) (omitted : α) : Option Nat :=
  let remaining := checks.erase omitted
  let candidates := rows.filter (guarded remaining)
  (trial candidates).findGap.map fun w => w.input.val.index

def isolates (rows : List (Probe α)) (checks : List α) (omitted : α) (i : Nat) : Bool :=
  checks.contains omitted && rows.any fun p =>
    p.index == i && guarded (checks.erase omitted) p && !p.supported && !guarded checks p

/-- The observable input to an arbitrary classifier using these checks. -/
def view (checks : List α) (p : Probe α) : Bool × List Bool :=
  (p.review, checks.map p.passes.contains)

/-- Can the available checks distinguish this unsupported approval from a
supported one? A collision rules out even non-conjunctive combinations. -/
def collision (rows : List (Probe α)) (checks : List α) (i : Nat) : Bool :=
  rows.any fun p => p.index == i && p.review && !p.supported &&
    rows.any fun q => target q && view checks p == view checks q

theorem insufficient (rows : List (Probe α)) (checks : List α) (i : Nat)
    (hit : collision rows checks i = true) :
    ¬ ∃ classify : Bool × List Bool → Bool, ∀ p ∈ rows, classify (view checks p) = target p := by
  simp only [collision, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hit
  obtain ⟨p, hp, ⟨_, bad⟩, q, hq, good, same⟩ := hit
  rintro ⟨f, correct⟩
  have eq := correct p hp
  rw [same, correct q hq, good] at eq
  simp at bad
  simp [target, bad] at eq

end Assurance.EvidenceAdequacy
