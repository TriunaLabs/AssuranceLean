import AssuranceLean.Language
import AssuranceLean.Profiles
set_option warningAsError true

namespace Assurance.Research
open AssuranceRuntime.ArtifactObservation (Verdict)

/-- One or more admitted observations, rescaled to the same exact integer unit.
    Mixed observations leave the assertion unresolved. -/
structure Sample where
  target : Int
  first : Int
  rest : List Int

def judge (k : Int) (xs : List Int) : Verdict :=
  if xs.all (· == k) then .matched
  else if xs.contains k then .indeterminate else .mismatch

assurance_evidence Agreement where
  input := Sample
  expected_type := Int
  observed_type := List Int
  expected := Sample.target
  observed := fun s => s.first :: s.rest
  classify := judge
  match_rule := fun s => ∀ x ∈ s.first :: s.rest, x = s.target
  conflicts := fun s => s.target ∉ s.first :: s.rest
  host := "Admit only observations with independently reviewed subject, units and scale."

assurance_discharge Agreement.MatchRule proof (by
  intro s
  change judge s.target (s.first :: s.rest) = .matched ↔ ∀ x ∈ s.first :: s.rest, x = s.target
  simp [judge]
  grind)
assurance_discharge Agreement.ConflictRule proof (by
  intro s
  change judge s.target (s.first :: s.rest) = .mismatch ↔ s.target ∉ s.first :: s.rest
  simp [judge]
  grind)
assurance_establish Agreement

assurance_requirement ObservedAgreement where
  id := "RS-01"
  revision := "1"
  description := "Classify a nonempty admitted sample at the reviewed scale."
  statement := ∀ s, (Agreement.evaluate s = .matched ↔ Agreement.isMatch s) ∧
    (Agreement.evaluate s = .mismatch ↔ Agreement.conflicts s) ∧
    (Agreement.evaluate s = .indeterminate ↔ ¬ Agreement.isMatch s ∧ ¬ Agreement.conflicts s)

assurance_trace observedAgreementProof from Agreement to ObservedAgreement

#guard Agreement.evaluate ⟨1,1,[1]⟩ == .matched
#guard Agreement.evaluate ⟨1,2,[2]⟩ == .mismatch
#guard Agreement.evaluate ⟨1,1,[2]⟩ == .indeterminate

theorem difference_impossible (a b c d x y reported : Int)
    (left : a ≤ x ∧ x ≤ b) (right : c ≤ y ∧ y ≤ d)
    (outside : reported < a - d ∨ b - c < reported) : x - y ≠ reported := by omega

structure Assertion where
  citation : String
  approvedCitation : String
  subject : String
  cohort : String
  premises : List Bool
  mapped : Bool
  qualifiers : Bool
  policy : Nat
  current : Nat
  benchmark : Bool
  training : Bool
  deriving Lean.FromJson

def permitted (a : Assertion) :=
  a.citation == a.approvedCitation && !a.citation.isEmpty && a.subject == a.cohort &&
  !a.subject.isEmpty && !a.premises.isEmpty && a.premises.all id && a.mapped &&
  a.qualifiers && a.policy == a.current && !(a.training && a.benchmark)

theorem gated (a : Assertion) (h : permitted a = true) :
    a.citation = a.approvedCitation ∧ a.subject = a.cohort ∧ (∀ p ∈ a.premises, p = true) ∧
    a.mapped = true ∧ a.qualifiers = true ∧ a.policy = a.current ∧
    (a.benchmark = true → a.training = false) := by
  simp [permitted] at h
  grind

theorem distinct_worlds : ∃ x y : Nat × Bool, x.1 = y.1 ∧ x.2 ≠ y.2 :=
  ⟨(25,true),(25,false),rfl,by decide⟩

inductive Edge where | support | attribution
  deriving DecidableEq

def carries (path : List Edge) := !path.isEmpty && path.all (· == .support)

theorem attribution (path : List Edge) (h : Edge.attribution ∈ path) : carries path = false := by
  simp [carries]
  grind
end Assurance.Research

namespace Assurance.Patent
def interval (start stop earliest latest : Nat) : String :=
  if start > stop || earliest > latest then "indeterminate"
  else if stop ≤ earliest then "within"
  else if start > latest then "outside" else "indeterminate"

theorem all_times (a b c d : Nat) (h : interval a b c d = "within") :
    ∀ x y, a ≤ x → x ≤ b → c ≤ y → y ≤ d → x ≤ y := by
  simp [interval] at h
  grind

theorem no_times (a b c d : Nat) (h : interval a b c d = "outside") :
    ∀ x y, a ≤ x → x ≤ b → c ≤ y → y ≤ d → y < x := by
  simp [interval] at h
  grind
end Assurance.Patent

namespace Assurance.Legal
inductive Fact where | timestamp | execution | sale
  deriving DecidableEq
def performed (facts : List Fact) := facts.contains .execution || facts.contains .sale
theorem timestamp_only : performed [.timestamp] = false := by decide
end Assurance.Legal

namespace Assurance.PaymentRetry
structure Request where
  prior : Option String
  payload : String
  amount : Nat
  approved : Bool
  deriving Lean.FromJson

def decideRetry (r : Request) : String :=
  if !r.approved || r.amount == 0 then "hold"
  else match r.prior with
    | none => "stage"
    | some key => if key == r.payload then "replay" else "conflict"

theorem never_stage_twice (r : Request) (k : String) :
    decideRetry {r with prior := some k} ≠ "stage" := by
  simp [decideRetry]
  grind

theorem exact_replay (r : Request) (h : decideRetry r = "replay") :
    r.prior = some r.payload ∧ r.amount > 0 ∧ r.approved = true := by
  unfold decideRetry at h
  split at h
  · contradiction
  split at h <;> simp_all <;> grind
end Assurance.PaymentRetry
