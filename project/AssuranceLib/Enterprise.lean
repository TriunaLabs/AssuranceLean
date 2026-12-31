import AssuranceLib.Operations
import Lean.Data.Json
set_option warningAsError true

namespace AssuranceLib.Enterprise
open Lean

/-- One persistent cell per tenant and logical operation. A credit is a separate
    accounting event. It does not erase the original dispatch. -/
inductive Status where
  | available | uncertain | received | absent | credited
  deriving DecidableEq, FromJson, ToJson

inductive Command where
  | commit | confirm | reject | compensate
  deriving DecidableEq, FromJson, ToJson

structure Account where
  status : Status
  balance : Nat
  spent : Nat
  effects : Nat
  audit : Nat
  deriving DecidableEq, FromJson, ToJson

structure Request where
  command : Command
  scope : String
  tenant : String
  worker : String
  writer : String
  epoch : Nat
  current : Nat
  tick : Nat
  expiry : Nat
  authorized : Bool
  correlated : Bool
  cost : Nat
  deriving FromJson

def entitled (r : Request) : Bool :=
  decide (r.scope = r.tenant ∧ r.worker = r.writer ∧ r.epoch = r.current ∧
          r.tick < r.expiry ∧ r.authorized = true)

def canCommit (a : Account) (r : Request) : Bool :=
  decide (r.command = .commit ∧ a.status = .available ∧ 0 < r.cost ∧ r.cost ≤ a.balance)

def step (a : Account) (r : Request) : Account :=
  if !entitled r then a
  else if canCommit a r then
    ⟨.uncertain, a.balance - r.cost, a.spent + r.cost, a.effects + 1, a.audit + 1⟩
  else if !r.correlated then a
  else match r.command, a.status with
    | .confirm, .uncertain => {a with status := .received}
    | .reject, .uncertain => {a with status := .absent}
    | .compensate, .absent => ⟨.credited, a.balance + a.spent, 0, a.effects, a.audit + 1⟩
    | _, _ => a

theorem conservation (a : Account) (r : Request) :
    (step a r).balance + (step a r).spent = a.balance + a.spent := by
  unfold step
  split
  · rfl
  split
  · rename_i h
    simp [canCommit] at h
    simp only
    omega
  split
  · rfl
  split <;> simp

theorem atomic (a : Account) (r : Request) :
    (step a r).effects ≠ a.effects ↔ entitled r = true ∧ canCommit a r = true := by
  by_cases e : entitled r = true
  · by_cases h : canCommit a r = true
    · simp [step, h, e]
    · simp [step, e, h]
      split
      · rfl
      split <;> rfl
  · simp [step, e]

theorem logged (a : Account) (r : Request) (h : (step a r).effects ≠ a.effects) :
    (step a r).audit = a.audit + 1 ∧ (step a r).spent = a.spent + r.cost ∧
    (step a r).status = .uncertain := by
  obtain ⟨e, ok⟩ := (atomic a r).mp h
  simp [step, e, ok]

theorem isolated (a : Account) (r : Request) (h : r.scope ≠ r.tenant) : step a r = a := by
  simp [step, entitled, h]

theorem fenced (a : Account) (r : Request) (h : r.epoch ≠ r.current ∨ r.expiry ≤ r.tick) :
    step a r = a := by
  rcases h with h | h
  · simp [step, entitled, h]
  · simp [step, entitled, Nat.not_lt.mpr h]

theorem no_reopen (a : Account) (r : Request) (h : a.status ≠ .available) :
    (step a r).status ≠ .available := by
  simp [step, canCommit, h]
  split <;> try assumption
  split <;> try assumption
  split <;> simp_all

theorem durable (a : Account) (rs : List Request) (h : a.status ≠ .available) :
    (rs.foldl step a).effects = a.effects := by
  induction rs generalizing a with
  | nil => rfl
  | cons r rs ih =>
    rw [List.foldl_cons, ih _ (no_reopen a r h)]
    apply Classical.byContradiction
    intro bad
    have ok := ((atomic a r).mp bad).2
    simp [canCommit, h] at ok

theorem credit_order (a : Account) (r : Request)
    (h : (step a r).status = .credited) (old : a.status ≠ .credited) :
    a.status = .absent ∧ r.command = .compensate ∧ r.correlated = true := by
  unfold step at h
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · contradiction
  split at h <;> simp_all

/-- Same logical operation, serialized contenders. -/
theorem one_winner (a : Account) (r s : Request) (h : (step a r).effects ≠ a.effects) :
    (step (step a r) s).effects = (step a r).effects := by
  exact durable (step a r) [s] (by rw [(logged a r h).2.2]; decide)

theorem independent_keys [DecidableEq K] (db : K → Account) (i j : K)
    (r s : Request) (h : i ≠ j) :
    writeCell (writeCell db i (step (db i) r)) j (step (db j) s) =
    writeCell (writeCell db j (step (db j) s)) i (step (db i) r) :=
  disjoint_commute _ _ _ _ _ h

/-- A frozen denominator is supplied by the contract owner, never the candidate. -/
inductive Observation where
  | accepted | rejected | missing
  deriving DecidableEq, FromJson

structure Score where
  passed : Nat
  rejected : Nat
  missing : Nat
  deriving ToJson

def score : List Observation → Score
  | [] => ⟨0, 0, 0⟩
  | x :: xs =>
    let s := score xs
    match x with
    | .accepted => {s with passed := s.passed + 1}
    | .rejected => {s with rejected := s.rejected + 1}
    | .missing => {s with missing := s.missing + 1}

theorem denominator (xs : List Observation) :
    (score xs).passed + (score xs).rejected + (score xs).missing = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [score] <;> omega

structure Deployment where
  known : Bool
  leastPrivilege : Bool
  isolatedTenant : Bool
  inventory : Bool
  covered : Bool
  observed : Bool
  driftFree : Bool
  current : Bool
  measured : Bool
  deriving FromJson

def eligible (d : Deployment) : Bool :=
  d.known && d.leastPrivilege && d.isolatedTenant && d.inventory && d.covered &&
  d.observed && d.driftFree && d.current && d.measured

theorem complete (d : Deployment) : eligible d = true ↔
    d.known = true ∧ d.leastPrivilege = true ∧ d.isolatedTenant = true ∧
    d.inventory = true ∧ d.covered = true ∧ d.observed = true ∧ d.driftFree = true ∧
    d.current = true ∧ d.measured = true := by
  simp [eligible, and_assoc]

def affected (uses changed : List String) : Bool := uses.any (changed.contains ·)

theorem selective (uses changed : List String) :
    affected uses changed = true ↔ ∃ k ∈ uses, k ∈ changed := by
  simp [affected]

end AssuranceLib.Enterprise
