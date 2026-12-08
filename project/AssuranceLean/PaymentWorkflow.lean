import AssuranceLean.Payment
set_option warningAsError true

namespace Assurance.Payment.Workflow

inductive Effect where
  | charge | audit
  deriving DecidableEq, Repr

/-- Authority supplied by the caller to this invocation. -/
structure Capabilities where
  charge : Bool
  audit : Bool
  deriving Repr

inductive Phase where
  | unpaid | awaitingAudit | settled
  deriving DecidableEq, Repr

inductive Fault where
  | denied (effect : Effect)
  | unauthorized | unencrypted | duplicateCharge | missingAudit | unexpectedAudit | invalidCount
  deriving DecidableEq, Repr

/-- A successful transaction reports the final paid state and its committed effects. -/
structure Receipt where
  paid : Bool
  effects : List Effect
  deriving DecidableEq, Repr

/-- Declarative semantics of complete transactions, independent of the interpreter.
    An empty program preserves a stable state. Charging requires an audit in
    the same transaction. A pending charge can only be completed by an audit. -/
def Settles (c : Capabilities) (r : Request) (initial : Phase)
    (program : List Effect) (paid : Bool) : Prop :=
  match initial with
  | .unpaid =>
    (program = [] ∧ paid = false) ∨
    (program = [.charge, .audit] ∧ paid = true ∧ r.authorized = true ∧
      r.encrypted = true ∧ c.charge = true ∧ c.audit = true)
  | .awaitingAudit => program = [.audit] ∧ paid = true ∧ c.audit = true
  | .settled => program = [] ∧ paid = true

/-- Evaluate an arbitrary program one operation at a time. Pending states are
    local to evaluation. A failed transaction returns only a fault. -/
private def interpret (c : Capabilities) (r : Request) : Phase → List Effect → Except Fault Bool
  | .unpaid, [] => .ok false
  | .awaitingAudit, [] => .error .missingAudit
  | .settled, [] => .ok true
  | phase, .charge :: rest =>
    if !c.charge then .error (.denied .charge)
    else if !r.authorized then .error .unauthorized
    else if !r.encrypted then .error .unencrypted
    else match phase with
      | .unpaid => interpret c r .awaitingAudit rest
      | _ => .error .duplicateCharge
  | phase, .audit :: rest =>
    if !c.audit then .error (.denied .audit)
    else match phase with
      | .awaitingAudit => interpret c r .settled rest
      | _ => .error .unexpectedAudit

private theorem interpret_iff (c : Capabilities) (r : Request) (initial : Phase)
    (program : List Effect) (paid : Bool) :
    interpret c r initial program = .ok paid ↔ Settles c r initial program paid := by
  induction program generalizing initial with
  | nil => cases initial <;> cases paid <;> simp [interpret, Settles]
  | cons op rest ih =>
    cases initial <;> cases op <;> simp only [interpret]
    all_goals (repeat' split) <;> simp_all [Settles] <;> grind

private def finish (program : List Effect) : Except Fault Bool → Except Fault Receipt
  | .ok paid => .ok ⟨paid, program⟩
  | .error reason => .error reason

/-- Public transaction boundary. The request's count supplies the initial state. -/
def execute (c : Capabilities) (r : Request) (program : List Effect) : Except Fault Receipt :=
  match r.count with
  | 0 => finish program (interpret c r .unpaid program)
  | 1 => finish program (interpret c r .settled program)
  | _ + 2 => .error .invalidCount

def Accepts (c : Capabilities) (r : Request) (program : List Effect) (out : Receipt) : Prop :=
  out.effects = program ∧
    ((r.count = 0 ∧ Settles c r .unpaid program out.paid) ∨
     (r.count = 1 ∧ Settles c r .settled program out.paid))

/-- Soundness and completeness at the public boundary for all requests,
    capability sets, programs and proposed receipts. -/
theorem execute_iff (c : Capabilities) (r : Request) (program : List Effect) (out : Receipt) :
    execute c r program = .ok out ↔ Accepts c r program out := by
  have finished (result : Except Fault Bool) :
      finish program result = .ok out ↔ out.effects = program ∧ result = .ok out.paid := by
    cases result <;> cases out <;> simp [finish] <;> grind
  match h : r.count with
  | 0 | 1 | _ + 2 => simp [execute, h, Accepts, finished, interpret_iff]

/-- The v0.9 payment policy expressed as an executable typed program. -/
def runPayment (c : Capabilities) (r : Request) : Except Fault Receipt :=
  execute c r (if r.authorized && r.encrypted && r.count == 0 then [.charge, .audit] else [])

def Receipt.toLegacy (out : Receipt) : Outcome Nat :=
  ⟨if out.paid then 1 else 0, out.effects.map fun
    | .charge => "charge"
    | .audit => "audit"⟩

/-- With both capabilities the typed workflow refines the original certified
    payment, including its charge count and ordered effect trace. -/
theorem refines_verifiedPayment (r : Request) (h : r.count ≤ 1) :
    (runPayment ⟨true, true⟩ r).map Receipt.toLegacy = .ok (verifiedPayment.run r) := by
  rcases r with ⟨auth, enc, count⟩
  change count ≤ 1 at h
  have small : count = 0 ∨ count = 1 := by omega
  rcases small with h0 | h1 <;> subst count <;> cases auth <;> cases enc <;> rfl

end Assurance.Payment.Workflow
