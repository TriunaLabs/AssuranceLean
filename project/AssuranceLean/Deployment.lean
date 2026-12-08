import AssuranceLean.Guard
import Lean.Data.Json
set_option warningAsError true

namespace Assurance.Deployment
open Lean

structure Target where
  worker : String
  action : String
  environment : String
  digest : String
  deriving DecidableEq, FromJson

structure Grant where
  scope : Target
  start : Nat
  expiry : Nat
  deriving FromJson

/-- The replay adapter authenticates the service time, grant and CI statement
    against role-specific historical trust roots before constructing an Input. -/
structure Input where
  attempt : String
  target : Target
  time : Nat
  grant : Grant
  testedDigest : String
  testsPassed : Bool
  ciSigner : String
  trustedCISigner : String
  suite : String
  deriving FromJson

inductive Verdict where
  | accept | wrongCI | wrongAction | testsFailed | wrongDigest | wrongScope | tooEarly | expired
  deriving DecidableEq, Repr

def covers (x : Input) : Prop :=
  x.ciSigner = x.trustedCISigner ∧ x.suite = "release" ∧ x.target.action = "deploy" ∧
  x.testsPassed = true ∧ x.testedDigest = x.target.digest ∧
  x.grant.scope.worker = x.target.worker ∧ x.grant.scope.action = x.target.action ∧
  x.grant.scope.environment = x.target.environment ∧ x.grant.scope.digest = x.target.digest ∧
  x.grant.start ≤ x.time ∧ x.time < x.grant.expiry

def evaluate (x : Input) : Verdict :=
  if x.ciSigner != x.trustedCISigner || x.suite != "release" then .wrongCI
  else if x.target.action != "deploy" then .wrongAction
  else if !x.testsPassed then .testsFailed
  else if x.testedDigest != x.target.digest then .wrongDigest
  else if x.grant.scope != x.target then .wrongScope
  else if x.time < x.grant.start then .tooEarly
  else if x.time ≥ x.grant.expiry then .expired
  else .accept

theorem accept_iff (x : Input) : evaluate x = .accept ↔ covers x := by
  rcases x with ⟨_, ⟨_, _, _, _⟩, _, ⟨⟨_, _, _, _⟩, _, _⟩, _, _, _, _, _⟩
  simp [evaluate, covers, Target.mk.injEq] <;> grind

/-- One authorized creation request carries the exact attempt and requested target. -/
def requests (x : Input) : List (String × Target) :=
  if evaluate x = .accept then [(x.attempt, x.target)] else []

/-- Deployment assumes authenticated evidence, scoped grants, and authoritative decision time. The emitted request must be mediated by the actual writer. -/
theorem request_guard {xs : List Input} {x : Input} {r : String × Target}
    (seen : (x, r) ∈ AssuranceLib.acceptedEffects requests xs) :
    covers x ∧ r = (x.attempt, x.target) := by
  apply AssuranceLib.accepted_guard (guard := fun c e => covers c ∧ e = (c.attempt, c.target)) _ seen
  intro c e h
  unfold requests at h
  split at h
  next accepted => exact ⟨(accept_iff c).mp accepted, List.mem_singleton.mp h⟩
  next => simp at h

end Assurance.Deployment

