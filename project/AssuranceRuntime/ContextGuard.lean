import Lean.Data.Json
set_option warningAsError true
namespace AssuranceRuntime.ContextGuard
open Lean

structure Label where
  sensitivity : Nat
  native : Bool
  trusted : Bool
  purposes : List String
  audience : List String
  expiry : Nat
  deriving FromJson, ToJson

def combine (a b : Label) : Label :=
  ⟨max a.sensitivity b.sensitivity, a.native || b.native, a.trusted && b.trusted,
   a.purposes.filter b.purposes.contains, a.audience.filter b.audience.contains,
   min a.expiry b.expiry⟩

def Restricts (c a : Label) : Prop :=
  a.sensitivity ≤ c.sensitivity ∧ (a.native = true → c.native = true) ∧
  (c.trusted = true → a.trusted = true) ∧
  (∀ x ∈ c.purposes, x ∈ a.purposes) ∧ (∀ x ∈ c.audience, x ∈ a.audience) ∧ c.expiry ≤ a.expiry

theorem ordinary (a b : Label) : Restricts (combine a b) a ∧ Restricts (combine a b) b := by
  simp [Restricts, combine]
  <;> grind

theorem lineage {a b c : Label} (x : Restricts b a) (y : Restricts c b) : Restricts c a := by
  unfold Restricts at *
  grind

structure Flow where
  label : Label
  purpose : String
  recipient : String
  now : Nat
  ceiling : Nat
  deriving FromJson

def portable (f : Flow) : Bool :=
  !f.label.native && f.label.trusted && decide (f.label.sensitivity ≤ f.ceiling) &&
  f.label.purposes.contains f.purpose && f.label.audience.contains f.recipient &&
  decide (f.now < f.label.expiry)

theorem no_native (f : Flow) (h : f.label.native = true) : portable f = false := by
  simp [portable, h]

structure Handshake where
  expected : String
  actual : String
  mandatory : List String
  retained : List String
  known : Bool
  lineageOK : Bool
  skill : Bool
  consent : Bool
  receiver : Bool
  grant : Bool
  now : Nat
  expiry : Nat
  deriving FromJson

def resume (h : Handshake) : Bool :=
  decide (h.expected = h.actual) && !h.mandatory.isEmpty &&
  h.mandatory.all h.retained.contains && h.known && h.lineageOK && h.skill &&
  h.consent && h.receiver && h.grant && decide (h.now < h.expiry)

theorem exact_resume (h : Handshake) : resume h = true ↔
    h.expected = h.actual ∧ h.mandatory ≠ [] ∧ (∀ k ∈ h.mandatory, k ∈ h.retained) ∧
    h.known = true ∧ h.lineageOK = true ∧ h.skill = true ∧ h.consent = true ∧
    h.receiver = true ∧ h.grant = true ∧ h.now < h.expiry := by
  simp [resume, and_assoc]

theorem no_implicit_authority (h : Handshake) : resume {h with grant := false} = false := by
  simp [resume]

structure Release where
  flow : Flow
  bound : String
  live : String
  covered : Bool
  authorized : Bool
  known : Bool
  used : Nat
  cost : Nat
  budget : Nat
  categories : List String
  deriving FromJson

def collision (xs : List String) : Bool := xs.contains "site" && xs.contains "time"

def allow (r : Release) : Bool :=
  portable r.flow && decide (r.bound = r.live) && r.covered && r.authorized && r.known &&
  !collision r.categories && decide (0 < r.cost ∧ r.used + r.cost ≤ r.budget)

theorem gates (r : Release) : allow r = true ↔
    portable r.flow = true ∧ r.bound = r.live ∧ r.covered = true ∧ r.authorized = true ∧
    r.known = true ∧ collision r.categories = false ∧ 0 < r.cost ∧ r.used + r.cost ≤ r.budget := by
  simp [allow, and_assoc]

def reserve (r : Release) : Nat := if allow r then r.used + r.cost else r.used

theorem limit (r : Release) (pre : r.used ≤ r.budget) : reserve r ≤ r.budget := by
  unfold reserve
  split
  · rename_i h
    exact ((gates r).mp h).2.2.2.2.2.2.2
  · exact pre

theorem no_unknown (r : Release) : allow {r with known := false} = false := by simp [allow]

theorem composite (r : Release) (s : "site" ∈ r.categories) (t : "time" ∈ r.categories) :
    allow r = false := by simp [allow, collision, s, t]

theorem stale (r : Release) (h : r.bound ≠ r.live) : reserve r = r.used := by
  simp [reserve, allow, h]

end AssuranceRuntime.ContextGuard
