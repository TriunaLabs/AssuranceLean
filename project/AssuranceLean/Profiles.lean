import AssuranceLean.Correspondence
set_option warningAsError true
namespace Assurance.Profiles
open Lean

structure Research where
  events : Nat
  total : Nat
  numerator : Nat
  denominator : Nat
  units : Bool
  cohort : Bool
  mapped : Bool
  deriving FromJson

def arithmetic (r : Research) : String :=
  if !r.units || !r.cohort || !r.mapped || r.total == 0 || r.denominator == 0 || r.events > r.total
  then "indeterminate"
  else if r.events * r.denominator == r.numerator * r.total then "established" else "refuted"

theorem exact_fraction {r : Research} (h : arithmetic r = "established") :
    r.units = true ∧ r.cohort = true ∧ r.mapped = true ∧ r.total ≠ 0 ∧ r.denominator ≠ 0 ∧
    r.events * r.denominator = r.numerator * r.total := by
  unfold arithmetic at h
  split at h
  · contradiction
  split at h <;> simp_all <;> grind

def feasibleUnion (a b n : Nat) : Bool := decide (max a b ≤ n ∧ n ≤ a + b)

theorem actual_union (a b overlap : Nat) (x : overlap ≤ a) (y : overlap ≤ b) :
    feasibleUnion a b (a+b-overlap) = true := by simp [feasibleUnion]; omega

structure Dossier where
  target : Correspondence.UseTarget
  limitations : List String
  references : List (List String)
  earliest : Nat
  latest : Nat
  cutoff : Nat
  scope : String
  facts : List Completeness.Witness
  conflicted : Bool
  deriving FromJson

def single (d : Dossier) : Bool :=
  !d.limitations.isEmpty && d.references.any fun r => d.limitations.all r.contains

theorem one_reference (d : Dossier) : single d = true ↔ d.limitations ≠ [] ∧
    ∃ r ∈ d.references, ∀ k ∈ d.limitations, k ∈ r := by simp [single]

def timing (d : Dossier) : String :=
  if d.earliest > d.latest then "indeterminate"
  else if d.latest ≤ d.cutoff then "within"
  else if d.earliest > d.cutoff then "outside" else "indeterminate"

def useRule (d : Dossier) := Correspondence.practice d.target d.limitations

def consistentUse (d : Dossier) :=
  Correspondence.validUse d.target d.earliest d.latest && Correspondence.agrees (useRule d) d.facts

def packet (d : Dossier) : Bool :=
  consistentUse d &&
  timing d == "within" && !d.limitations.isEmpty &&
  d.limitations.all (fun k => !k.trimAscii.isEmpty) && !d.conflicted &&
  Completeness.complete .priorUse d.scope d.facts

theorem supported {d : Dossier} (h : packet d = true) :
    d.earliest ≤ d.latest ∧ d.latest ≤ d.cutoff ∧ d.conflicted = false ∧
    d.limitations ≠ [] ∧ Completeness.complete .priorUse d.scope d.facts = true := by
  simp [packet, timing] at h
  grind

theorem use_correspondence {d : Dossier} (h : packet d = true) :
    ∀ k ∈ Completeness.required .priorUse,
      ∃ w ∈ d.facts, w.kind = k ∧ w.scope = d.scope ∧ w.supported = true ∧
        useRule d k = some w.body.compress := by
  have ok : Correspondence.agrees (useRule d) d.facts = true := by
    simp [packet, consistentUse] at h
    grind
  exact fun _ hk => Correspondence.supported_role (supported h).2.2.2.2 ok hk

theorem prior_use_complete {d : Dossier} (h : packet d = true) :
    d.facts.length = 7 ∧ ∀ k ∈ Completeness.required .priorUse,
      ∃ w ∈ d.facts, w.kind = k ∧ w.scope = d.scope ∧
        Completeness.isPin w.digest = true ∧ w.supported = true := by
  have ok := (supported h).2.2.2.2
  exact ⟨((Completeness.complete_iff ..).mp ok).2.1,
         fun _ hk => Completeness.required_witness ok hk⟩

def remove (held approved : Bool) := !held && approved

theorem held (a : Bool) : remove true a = false := by simp [remove]

inductive Grade where
  | yes | no | unknown
  deriving DecidableEq, FromJson

def invoice (checks : List Grade) : Bool :=
  checks.length == 7 && checks.all (· == .yes)

theorem all_required (xs : List Grade) : invoice xs = true ↔
    xs.length = 7 ∧ ∀ x ∈ xs, x = .yes := by simp [invoice]

structure Motion where
  intended : Int
  observed : Int
  tolerance : Nat
  bound : Nat
  delay : Nat
  deadline : Nat
  sameRig : Bool
  deriving FromJson

def matched (m : Motion) : Bool :=
  m.sameRig && decide ((m.observed - m.intended).natAbs ≤ m.tolerance ∧
    m.observed.natAbs ≤ m.bound ∧ m.delay ≤ m.deadline)

theorem virtual_only (m : Motion) : matched m = true ↔
    m.sameRig = true ∧ (m.observed - m.intended).natAbs ≤ m.tolerance ∧
    m.observed.natAbs ≤ m.bound ∧ m.delay ≤ m.deadline := by simp [matched]

end Assurance.Profiles
