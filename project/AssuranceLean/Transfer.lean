import AssuranceLean.Knowledge

set_option warningAsError true

namespace Assurance.Transfer
open Knowledge Revalidation

variable {Key : Type} [DecidableEq Key]

/-- Discovery sees the implementation and contract before the destination result. -/
def matchesKey (src dst : Entry Key) : Bool :=
  src.workspace == dst.workspace && src.profile != dst.profile &&
    src.contract == dst.contract && decide (src.key = dst.key)

def discover (bank : List (Entry Key)) (dst : Entry Key) : List (Entry Key) :=
  bank.filter fun src => matchesKey src dst

/-- A match is a proposal. The caller must supply a checked destination
observation and the domain-specific correspondence between the two. -/
def compatible (src dst : Entry Key) (correspondence : Bool) : Bool :=
  matchesKey src dst && decide (src.finding = dst.finding) && correspondence

theorem same_finding {src dst : Entry Key} {ok : Bool}
    (h : compatible src dst ok = true) : src.finding = dst.finding := by
  simp only [compatible, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

/-- Includes dependencies of the source certificate, receiving adapter and
shared contract. A change affects an application only through its own pins. -/
def affected (a b : Snapshot) (pins : List Pin) : Bool :=
  pins.any fun p => decide (a.lookup p ≠ b.lookup p)

def refresh (a b : Snapshot) (pins : List Pin) : Bool :=
  if affected a b pins then current b pins else current a pins

theorem refresh_eq_full (a b : Snapshot) (pins : List Pin) :
    refresh a b pins = current b pins := by
  unfold refresh
  split
  · rfl
  · rename_i quiet
    apply unchanged
    intro p hp
    apply Classical.byContradiction
    intro h
    exact quiet (List.any_eq_true.mpr ⟨p, hp, decide_eq_true h⟩)

theorem blocked {a b : Snapshot} {pins : List Pin} {p : Pin}
    (hp : p ∈ pins) (no : b.lookup p ≠ .supported) : refresh a b pins = false := by
  rw [refresh_eq_full]
  exact Bool.eq_false_iff.mpr fun h => no (requires_support h hp)

end Assurance.Transfer
