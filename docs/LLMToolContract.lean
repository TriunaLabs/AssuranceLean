import AssuranceLean.Guard
import AssuranceLean.Language
set_option warningAsError true

namespace LLMToolContract

/-- Immutable action arguments in this example. The host supplies the authority context. -/
structure Message where
  tenant : String
  recipient : String
  body : String
  deriving DecidableEq, Repr

inductive Proposal where
  | draft (message : Message)
  | send (message : Message)
  deriving DecidableEq, Repr

structure Context where
  tenant : String
  approvedSend : Option Message

/-- The policy is independent of the model that generated the proposal. -/
def Permitted (ctx : Context) : Proposal → Prop
  | .draft m => m.tenant = ctx.tenant
  | .send m => m.tenant = ctx.tenant ∧ ctx.approvedSend = some m

/-- Output is a list of actions for the host to dispatch. An empty list emits nothing. -/
def emit (ctx : Context) (p : Proposal) : List Proposal :=
  match p with
  | .draft m => if m.tenant == ctx.tenant then [p] else []
  | .send m =>
      if m.tenant == ctx.tenant && ctx.approvedSend == some m then [p] else []

theorem emitted_iff (ctx : Context) (p effect : Proposal) :
    effect ∈ emit ctx p ↔ effect = p ∧ Permitted ctx p := by
  cases p <;> simp [emit, Permitted, and_comm]

/-- The generic guard rule retains the context of each proposal across a run. -/
theorem authorized_in_history {calls : List (Context × Proposal)} {c : Context × Proposal}
    {effect : Proposal}
    (seen : (c, effect) ∈ AssuranceLib.acceptedEffects (fun x => emit x.1 x.2) calls) :
    Permitted c.1 effect := by
  apply AssuranceLib.accepted_guard (guard := fun x e => Permitted x.1 e) _ seen
  intro x e h
  obtain ⟨rfl, allowed⟩ := (emitted_iff x.1 x.2 e).mp h
  exact allowed

def runTool (input : Context × Proposal) : Bool × List Proposal :=
  let effects := emit input.1 input.2
  (!effects.isEmpty, effects)

assurance_effects Outbound where
  input := Context × Proposal
  output := Bool
  effect := Proposal
  requires fun _ => True
  ensures fun input accepted => accepted = true ↔ Permitted input.1 input.2
  permits fun input effect => effect = input.2 ∧ Permitted input.1 effect
  using runTool
  host := "Authenticate tenant and exact message approval, and mediate every external send."

assurance_discharge Outbound.Guarantee proof (by
  intro ⟨ctx, p⟩ _
  change (!(emit ctx p).isEmpty) = true ↔ Permitted ctx p
  cases p <;> simp [emit, Permitted] <;> split <;> simp_all)
assurance_discharge Outbound.Allowed proof (by
  intro ⟨ctx, p⟩ _ e member
  obtain ⟨rfl, allowed⟩ := (emitted_iff ctx p e).mp member
  exact ⟨rfl, allowed⟩)
assurance_establish Outbound
#assurance_explain Outbound

private def msg : Message := ⟨"tenant-a", "reader@example.org", "Draft reply"⟩
private def pending : Context := ⟨"tenant-a", none⟩
private def approved : Context := ⟨"tenant-a", some msg⟩

example : emit pending (.draft msg) = [.draft msg] := rfl
example : emit pending (.send msg) = [] := rfl
example : emit approved (.send msg) = [.send msg] := rfl
example : emit approved (.send { msg with recipient := "other@example.org" }) = [] := rfl
example : emit approved (.send { msg with body := "Changed reply" }) = [] := rfl
example : emit pending (.draft { msg with tenant := "tenant-b" }) = [] := rfl
example : emit ⟨"tenant-b", some msg⟩ (.send msg) = [] := rfl

#print axioms emitted_iff
#print axioms authorized_in_history
end LLMToolContract
