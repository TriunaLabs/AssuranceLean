import AssuranceLean.Transfer

set_option warningAsError true

namespace Assurance.SemanticTransfer
open Knowledge

variable {A B Input Output : Type} [DecidableEq Output]

/-- The original key stays in the registry. Project to a shared observation
space only for comparing implementations of the same scoped contract. -/
def observed (entry : Entry A) (values : List Output) : Entry (List Output) :=
  ⟨entry.workspace, entry.profile, entry.contract, values, entry.finding⟩

/-- Compare an ordered, measured source table against a target interpreter.
Require a separate destination replay, even on an exact table match. -/
def check (src : Entry A) (dst : Entry B) (inputs : List Input)
    (source : List Output) (interpret : B → Input → Output) (replay : Bool) : Bool :=
  !inputs.isEmpty &&
    Transfer.compatible (observed src source) (observed dst (inputs.map (interpret dst.key))) replay

theorem checked {src : Entry A} {dst : Entry B} {inputs : List Input}
    {source : List Output} {interpret : B → Input → Output} {replay : Bool}
    (h : check src dst inputs source interpret replay = true) :
    source = inputs.map (interpret dst.key) ∧ src.finding = dst.finding ∧ replay = true := by
  simp only [check, Transfer.compatible, Transfer.matchesKey, observed, Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.2.1.1.2, of_decide_eq_true h.2.1.2, h.2.2⟩

theorem agreement {src : Entry A} {dst : Entry B} {inputs : List Input}
    {measure : A → Input → Output} {interpret : B → Input → Output} {replay : Bool}
    (h : check src dst inputs (inputs.map (measure src.key)) interpret replay = true)
    {x : Input} (hx : x ∈ inputs) : measure src.key x = interpret dst.key x :=
  List.map_eq_map_iff.mp (checked h).1 x hx

end Assurance.SemanticTransfer
