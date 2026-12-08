import AssuranceLib.Operations
import Lean.Data.Json
set_option warningAsError true
namespace AssuranceRuntime
open Lean

inductive Effect where | charge | audit | rollout
  deriving DecidableEq, Repr, FromJson, ToJson

inductive Operation where | payment | deployment
  deriving DecidableEq, FromJson

def required : Operation → List Effect
  | .payment => [.charge, .audit]
  | .deployment => [.rollout]

structure Scope where
  tenant : String
  artifact : String
  policy : String
  state : String
  deriving DecidableEq, FromJson

structure Target where
  scope : Scope
  subject : String
  worker : String
  environment : String
  deriving DecidableEq, FromJson

structure Window where
  start : Nat
  expiry : Nat
  deriving FromJson

def Window.valid (w : Window) (t : Nat) : Bool := decide (w.start ≤ t ∧ t < w.expiry)

structure Input where
  wanted : Target
  grant : Target
  evidence : Scope
  activeTenant : String
  activePolicy : String
  activeState : String
  operation : Operation
  allowed : List Effect
  feedTime : Window
  grantTime : Window
  evidenceTime : Window
  now : Nat
  unrevoked : Bool
  passed : Bool
  authorized : Bool
  encrypted : Bool
  deriving FromJson

/-- Every argument comes from verified documents, the serialized authority head or the service clock. -/
def applicable (i : Input) : Bool :=
  decide (i.wanted = i.grant ∧ i.wanted.scope = i.evidence ∧
          i.activeTenant = i.wanted.scope.tenant ∧ i.activePolicy = i.wanted.scope.policy ∧
          i.activeState = i.wanted.scope.state) &&
  i.feedTime.valid i.now && i.grantTime.valid i.now && i.evidenceTime.valid i.now &&
  i.unrevoked && i.passed && (i.operation != .payment || (i.authorized && i.encrypted))

def Authorized (i : Input) (e : Effect) : Prop :=
  i.wanted = i.grant ∧ i.wanted.scope = i.evidence ∧
  i.activeTenant = i.wanted.scope.tenant ∧ i.activePolicy = i.wanted.scope.policy ∧ i.activeState = i.wanted.scope.state ∧
  i.feedTime.start ≤ i.now ∧ i.now < i.feedTime.expiry ∧
  i.grantTime.start ≤ i.now ∧ i.now < i.grantTime.expiry ∧
  i.evidenceTime.start ≤ i.now ∧ i.now < i.evidenceTime.expiry ∧
  i.unrevoked = true ∧ i.passed = true ∧
  (i.operation = .payment → i.authorized = true ∧ i.encrypted = true) ∧ e ∈ i.allowed

def plan (i : Input) : Option (List Effect) :=
  if applicable i && (required i.operation).all (fun e => decide (e ∈ i.allowed)) then some (required i.operation) else none

private theorem applicable_iff (i : Input) (e : Effect) :
    (applicable i = true ∧ e ∈ i.allowed) ↔ Authorized i e := by
  cases h : i.operation <;> simp [Authorized, applicable, Window.valid, h] <;> grind

/-- The returned list is the exact ordered workflow and every member is authorized at the boundary. -/
theorem plan_iff (i : Input) (ops : List Effect) :
    plan i = some ops ↔ ops = required i.operation ∧ ∀ e ∈ ops, Authorized i e := by
  constructor
  · intro h
    unfold plan at h
    split at h
    next ok =>
      cases h
      obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp ok
      refine ⟨rfl, fun e mem => (applicable_iff i e).mp ⟨a, ?_⟩⟩
      simpa using (List.all_eq_true.mp b e mem)
    next => contradiction
  · rintro ⟨rfl, all⟩
    have nonempty : ∃ e, e ∈ required i.operation := by cases i.operation <;> simp [required]
    obtain ⟨e, member⟩ := nonempty
    have a := ((applicable_iff i e).mpr (all e member)).1
    have b : (required i.operation).all (fun op => decide (op ∈ i.allowed)) = true := by
      apply List.all_eq_true.mpr
      intro op mem
      simpa using ((applicable_iff i op).mpr (all op mem)).2
    simp [plan, a, b]
/-- Every effect emitted over many service calls is authorized in the context of its own call.
    The adapter must authenticate and sample that context at the physical effect boundary. -/
theorem boundary_guard {calls : List Input} {i : Input} {e : Effect}
    (seen : (i,e) ∈ AssuranceLib.acceptedEffects (fun x => (plan x).getD []) calls) : Authorized i e := by
  apply AssuranceLib.accepted_guard (guard := Authorized) _ seen
  intro x effect emitted
  cases h : plan x with
  | none => simp [h] at emitted
  | some ops =>
    apply ((plan_iff x ops).mp h).2
    simpa [h] using emitted
end AssuranceRuntime


