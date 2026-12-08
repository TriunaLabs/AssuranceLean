import AssuranceLib
import AssuranceRuntime.ArtifactObservation

set_option warningAsError true
namespace MoreExamples
open AssuranceLib

namespace Support
structure Ticket where
  waitMinutes : Nat
  privateNote : String

-- The support dashboard is allowed to disclose a time band.
def band (t : Ticket) : Nat := t.waitMinutes / 15
def publish (n : Nat) : String := "band " ++ toString n

theorem dashboard_privacy :
    Noninterfering Ticket.waitMinutes id (publish ∘ band) := by
  apply flow_compose (mid := id)
  · intro a b same
    simp [id, band, same]
  · intro a b same
    exact congrArg publish same

-- A diagnostic field that exposes the note length breaks this policy.
def debugView (t : Ticket) := (band t, t.privateNote.length)

example : ¬ Noninterfering Ticket.waitMinutes id debugView := by
  intro secure
  have equal := secure ⟨30, ""⟩ ⟨30, "x"⟩ rfl
  contradiction
end Support

namespace ReleaseCache
inductive Fact where | tests | policy | now | label
  deriving DecidableEq

def reads := [Fact.tests, Fact.policy, Fact.now]
def decideRelease : List Nat → Bool
  | [tests, policy, now] => tests == 1 && policy == 7 && now < 100
  | _ => false

def result (lookup : Fact → Nat) := fromEvidence reads lookup decideRelease

theorem relabel (lookup : Fact → Nat) (newLabel : Nat) :
    result lookup = result (fun k => if k = .label then newLabel else lookup k) := by
  apply unaffected_evidence
  intro k member
  cases k <;> simp_all [reads]

def facts (now : Nat) : Fact → Nat
  | .tests => 1
  | .policy => 7
  | .now => now
  | .label => 0

example : result (facts 99) = true := rfl
example : result (facts 100) = false := rfl
end ReleaseCache

#print axioms Support.dashboard_privacy
#print axioms ReleaseCache.relabel
#print axioms AssuranceRuntime.ArtifactObservation.matched_iff
#print axioms AssuranceRuntime.ArtifactObservation.mismatch_iff
#print axioms AssuranceRuntime.ArtifactObservation.indeterminate_iff
end MoreExamples
