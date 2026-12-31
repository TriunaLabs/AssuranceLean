import AssuranceLib.Enterprise
set_option warningAsError true

namespace AssuranceLean.Rust
open AssuranceLib.Enterprise

/-- Mathematical interpretation of the branch order in review_cell::transition.
    The host must still establish the word bounds and compiled correspondence. -/
def transition (a : Account) (r : Request) : Account :=
  if r.scope != r.tenant || r.worker != r.writer || r.epoch != r.current ||
      r.tick >= r.expiry || !r.authorized then a
  else match a.status, r.command with
    | .available, .commit =>
      if r.cost == 0 || r.cost > a.balance then a
      else ⟨.uncertain, a.balance - r.cost, a.spent + r.cost, a.effects + 1, a.audit + 1⟩
    | .uncertain, .confirm => if r.correlated then {a with status := .received} else a
    | .uncertain, .reject => if r.correlated then {a with status := .absent} else a
    | .absent, .compensate =>
      if r.correlated then ⟨.credited, a.balance + a.spent, 0, a.effects, a.audit + 1⟩ else a
    | _, _ => a

theorem correspondence (a : Account) (r : Request) : transition a r = step a r := by
  have deny : (r.scope != r.tenant || r.worker != r.writer || r.epoch != r.current ||
      r.tick >= r.expiry || !r.authorized) = (!entitled r) := by
    apply Bool.eq_iff_iff.mpr
    simp [entitled, or_assoc]
  unfold transition step
  rw [deny]
  split
  · rfl
  have costs : (r.cost == 0 || decide (r.cost > a.balance)) = true ↔
      ¬(0 < r.cost ∧ r.cost ≤ a.balance) := by simp; omega
  cases hs : a.status <;> cases hc : r.command <;> cases hr : r.correlated <;>
    simp [canCommit, hs, hc, costs] <;> split <;> split <;> first | rfl | omega

end AssuranceLean.Rust
