import AssuranceLean.Adequacy

set_option warningAsError true
open Assurance
namespace AdequacyControls

-- Synthetic aggregate counts. The true overlap is unavailable.
namespace Research
abbrev Estimate := Nat → Nat → Nat

assurance_requirement Lower for Estimate on (Nat × Nat) where
  id := "union.minimum" revision := "1" description := "Cover each component."
  statement := fun f x => max x.1 x.2 ≤ f x.1 x.2
assurance_requirement Upper for Estimate on (Nat × Nat) where
  id := "union.maximum" revision := "1" description := "Do not exceed the sum."
  statement := fun f x => f x.1 x.2 ≤ x.1 + x.2
assurance_requirement_set Bounds for Estimate on (Nat × Nat) where
  id := "union" revision := "1" members := [Lower, Upper]

def model (overlap : Nat) : AdequacyStudy.Candidate Bounds :=
  ⟨fun a b => a + b - min overlap (min a b), by
    intro x r h
    simp [Bounds] at h
    rcases h with rfl | rfl <;> simp [Lower, Upper] <;> omega⟩

assurance_adequacy Count of Bounds on (Nat × Nat) observing Nat where
  admits := fun _ => True
  observe := fun f x => f x.1 x.2

def counts : Count.Trial where
  reference := model 0
  alternatives := (List.range 32).map fun i => model (i+1)
  probes := [⟨(179,32), trivial⟩]

assurance_discharge Count.Gap proof (counts.gap_of_found (by decide))
#assurance_adequacy Count search counts

-- A weaker observation is determined by the very same rules.
assurance_adequacy BelowReported of Bounds on (Nat × Nat) observing Bool where
  admits := fun x => x = (179,32)
  observe := fun f x => decide (f x.1 x.2 < 212)

assurance_discharge BelowReported.Determined proof (by
  apply BelowReported.of_reference (model 0) ⟨(179,32), rfl⟩
  intro f meets x h
  change x = (179,32) at h
  subst x
  have bound := meets (179,32) Upper (by simp [Bounds])
  change f 179 32 ≤ 179 + 32 at bound
  change decide (f 179 32 < 212) = true
  exact decide_eq_true (by omega))
#assurance_adequacy BelowReported

-- Sampling only a zero component hides the disagreement.
def narrow : Count.Trial := { counts with probes := [⟨(0,32), trivial⟩] }
#guard narrow.findGap.isNone
theorem narrow_agrees : narrow.BoundedAgreement :=
  narrow.bounded_of_search rfl rfl (by decide)
example : ¬ Count.Determined := Count.gap_excludes_determinacy Count.Gap.checked
#eval narrow.summary

assurance_adequacy Unknown of Bounds on Nat observing Nat where
  admits := fun _ => False
  observe := fun f a => f a a
example : ¬ Unknown.Determined := fun h => by
  obtain ⟨x, hx⟩ := h.2.1
  exact hx
#assurance_adequacy Unknown

/-- error: trial belongs to a different adequacy study -/
#guard_msgs in
#assurance_adequacy Unknown search counts

-- A different assertion with a convenient name is not evidence.
def Spoof := Count
def Spoof.Gap : Prop := True
theorem Spoof.Gap.checked : Spoof.Gap := trivial
/-- error: AdequacyControls.Research.Spoof.Gap differs from the assessment obligation -/
#guard_msgs in
#assurance_adequacy Spoof
end Research

namespace PriorUse

/-- Synthetic evidence routing only. The flags are supplied observations, not facts established by Lean. -/
structure Evidence where
  deployed : Bool
  enabled : Bool
  executionRecorded : Bool
  deriving Repr, DecidableEq

abbrev Route := Evidence → Bool
def complete (x : Evidence) := x.deployed && x.enabled && x.executionRecorded

assurance_requirement Records for Route on Evidence where
  id := "records" revision := "1" description := "Require deployment and execution records."
  statement := fun f x => f x = true → x.deployed && x.executionRecorded
assurance_requirement Progress for Route on Evidence where
  id := "review" revision := "1" description := "Route the complete example for review."
  statement := fun f x => complete x = true → f x = true
assurance_requirement_set Basic for Route on Evidence where
  id := "review" revision := "1" members := [Records, Progress]

def flags := [true, false]
def inputs : List Evidence :=
  flags.flatMap fun d => flags.flatMap fun e => flags.map fun r => ⟨d,e,r⟩

-- Generate all four decisions for the two possible flag states after both records arrive.
def proposals : List Route :=
  flags.flatMap fun enabledResult => flags.map fun disabledResult => fun x =>
    x.deployed && x.executionRecorded && (if x.enabled then enabledResult else disabledResult)

def accepts (f : Route) (x : Evidence) : Bool :=
  (!f x || (x.deployed && x.executionRecorded)) && (!complete x || f x)

theorem accepts_iff (f : Route) : inputs.all (accepts f) = true ↔ Basic.Meets f := by
  rw [List.all_eq_true]
  have all (x : Evidence) : x ∈ inputs := by
    rcases x with ⟨d,e,r⟩
    cases d <;> cases e <;> cases r <;> decide
  constructor
  · intro h x rule mem
    have ok := h x (all x)
    simp [Basic] at mem
    rcases mem with rfl | rfl <;> cases out : f x <;>
      simp [accepts, Records, Progress, out] at ok ⊢ <;> simp_all
  · intro h x _
    have r := h x Records (by simp [Basic])
    have p := h x Progress (by simp [Basic])
    cases out : f x <;> simp [accepts, Records, Progress, out] at r p ⊢ <;> simp_all

def check (f : Route) : Decidable (Basic.Meets f) :=
  decidable_of_iff _ (accepts_iff f)

def compliant := AdequacyStudy.candidates Basic proposals check
#guard compliant.length == 2

def baseline : AdequacyStudy.Candidate Basic :=
  ⟨complete, (accepts_iff _).mp (by decide)⟩

assurance_adequacy Routing of Basic on Evidence observing Bool where
  admits := fun _ => True
  observe := fun f x => f x
def options : Routing.Trial where
  reference := baseline
  alternatives := compliant
  probes := inputs.map fun x => ⟨x, trivial⟩

assurance_discharge Routing.Gap proof (options.gap_of_found (by decide))
#assurance_adequacy Routing search options

assurance_requirement Enabled for Route on Evidence where
  id := "feature" revision := "1" description := "Require evidence the feature was enabled."
  statement := fun f x => f x = true → x.enabled = true
assurance_requirement_set Reviewed for Route on Evidence where
  id := "review" revision := "2" members := [Records, Progress, Enabled]
assurance_adequacy Strict of Reviewed on Evidence observing Bool where
  admits := fun _ => True
  observe := fun f x => f x

def reference : AdequacyStudy.Candidate Reviewed :=
  ⟨complete, by
    rintro ⟨d,e,r⟩ rule h
    simp [Reviewed] at h
    rcases h with rfl | rfl | rfl <;> cases d <;> cases e <;> cases r <;>
      simp [Records, Progress, Enabled, complete]⟩

assurance_discharge Strict.Determined proof (by
  apply Strict.of_reference reference ⟨⟨true,true,true⟩, trivial⟩
  intro f meets x _
  have recs := meets x Records (by simp [Reviewed])
  have enabled := meets x Enabled (by simp [Reviewed])
  have ok := meets x Progress (by simp [Reviewed])
  change f x = complete x
  apply Bool.eq_iff_iff.mpr
  exact ⟨fun h => by
    have he : x.enabled = true := enabled h
    have both : (x.deployed && x.executionRecorded) = true := recs h
    simp [complete, he, both], ok⟩)
#assurance_adequacy Strict
end PriorUse
end AdequacyControls
