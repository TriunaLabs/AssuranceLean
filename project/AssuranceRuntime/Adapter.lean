import AssuranceRuntime.Authority
set_option warningAsError true
namespace AssuranceRuntime.Adapter
open Lean

structure Identity where
  tenant : String
  subject : String
  attempt : String
  artifact : String
  deriving DecidableEq, FromJson, ToJson

structure Intent where
  operation : Operation
  payer : String
  payee : String
  units : Nat
  body : String
  deriving FromJson

/-- Observation of an append to the application store, in database insertion order. -/
structure Row where
  id : Identity
  effect : Effect
  payer : String
  payee : String
  units : Nat
  body : String
  deriving DecidableEq, FromJson, ToJson

def rowFor (id : Identity) (a : Intent) (e : Effect) : Row :=
  match e with
  | .charge | .audit => ⟨id, e, a.payer, a.payee, a.units, ""⟩
  | .rollout => ⟨id, e, "", "", 0, a.body⟩

def observe (id : Identity) (a : Intent) : List Row :=
  (required a.operation).map (rowFor id a)

def conforms (id : Identity) (a : Intent) (rows : List Row) : Bool :=
  decide (rows = observe id a)

theorem tags (id : Identity) (a : Intent) :
    (observe id a).map Row.effect = required a.operation := by
  cases h : a.operation <;> simp [observe, h, required, rowFor]

/-- A committed batch accepted by the observation checker has exactly the expected content,
    multiplicity, order and scope. Each row's effect is authorized by the accepted plan. -/
theorem correspondence (i : Input) (a : Intent) (attempt : String) (ops : List Effect)
    (rows : List Row) (kind : a.operation = i.operation)
    (accepted : plan i = some ops)
    (checked : conforms ⟨i.wanted.scope.tenant,i.wanted.subject,attempt,i.wanted.scope.artifact⟩ a rows = true) :
    rows = observe ⟨i.wanted.scope.tenant,i.wanted.subject,attempt,i.wanted.scope.artifact⟩ a ∧
    rows.map Row.effect = ops ∧ ∀ r ∈ rows, Authorized i r.effect := by
  have exactRows := of_decide_eq_true checked
  obtain ⟨ordered, auth⟩ := (plan_iff i ops).mp accepted
  have effects : rows.map Row.effect = ops := by rw [exactRows, tags, kind, ← ordered]
  refine ⟨exactRows, effects, ?_⟩
  intro r mem
  exact auth _ (effects ▸ List.mem_map_of_mem mem)

/-- The local ledger projects every transfer to two equal and opposite postings. -/
def postings (row : Row) : List (String × Int) :=
  if row.effect = .charge then [(row.payer, -(Int.ofNat row.units)), (row.payee, row.units)] else []

theorem transfer_balances (id : Identity) (a : Intent) :
    ((observe id a).flatMap postings |>.map Prod.snd).sum = 0 := by
  cases h : a.operation <;> simp [observe, h, required, rowFor, postings] <;> omega

structure Sample where
  id : Identity
  intent : Intent
  rows : List Row
  deriving FromJson
end AssuranceRuntime.Adapter
