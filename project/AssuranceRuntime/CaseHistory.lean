import Lean.Data.Json
set_option warningAsError true
namespace AssuranceRuntime.CaseHistory
open Lean

/-- An immutable evidence revision and the time at which the policy used it. -/
structure Use where
  revision : String
  tick : Nat
  deriving FromJson, ToJson

/-- Ordered chain from a decision's immediate evidence to its supporting sources. -/
abbrev Path := List Use

structure Receipt where
  tenant : String
  id : String
  sequence : Nat
  paths : List Path
  deriving FromJson, ToJson

structure Correction where
  tenant : String
  revision : String
  since : Nat
  stop : Option Nat
  deriving FromJson, ToJson

def Covers (c : Correction) (u : Use) : Prop :=
  u.revision = c.revision ∧ c.since ≤ u.tick ∧ ∀ stop ∈ c.stop.toList, u.tick < stop

def covers (c : Correction) (u : Use) : Bool :=
  u.revision == c.revision && decide (c.since ≤ u.tick) && c.stop.all (u.tick < ·)

theorem covers_iff (c : Correction) (u : Use) : covers c u = true ↔ Covers c u := by
  cases c with
  | mk tenant rev start stop => cases stop <;> simp [covers, Covers, and_assoc]

def matchingPaths (c : Correction) (r : Receipt) : List Path :=
  if r.tenant = c.tenant then r.paths.filter (fun p => p.any (covers c)) else []

def affected (c : Correction) (cutoff : Nat) (receipts : List Receipt) : List Receipt :=
  receipts.filter fun r => decide (r.sequence ≤ cutoff) && !(matchingPaths c r).isEmpty

theorem path_iff (c : Correction) (r : Receipt) (p : Path) :
    p ∈ matchingPaths c r ↔ r.tenant = c.tenant ∧ p ∈ r.paths ∧ ∃ u ∈ p, Covers c u := by
  by_cases h : r.tenant = c.tenant <;> simp [matchingPaths, h, covers_iff]

/-- Exact forward impact, including dependencies reached through intermediate evidence. -/
theorem affected_iff (c : Correction) (cutoff : Nat) (rs : List Receipt) (r : Receipt) :
    r ∈ affected c cutoff rs ↔ r ∈ rs ∧ r.sequence ≤ cutoff ∧ r.tenant = c.tenant ∧
      ∃ p ∈ r.paths, ∃ u ∈ p, Covers c u := by
  simp only [affected, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.isEmpty_eq_false_iff]
  constructor
  · rintro ⟨mem, time, nonempty⟩
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ nonempty
    obtain ⟨tenant, path, witness⟩ := (path_iff c r p).mp hp
    exact ⟨mem, time, tenant, p, path, witness⟩
  · rintro ⟨mem, time, tenant, p, path, witness⟩
    have h := (path_iff c r p).mpr ⟨tenant, path, witness⟩
    exact ⟨mem, time, List.ne_nil_of_mem h⟩

structure Notice where
  sequence : Nat
  correction : Correction
  deriving FromJson, ToJson

/-- Knowledge time is the ledger sequence. Effective time is carried by each evidence use. -/
def reasonsAt (r : Receipt) (cutoff : Nat) (notices : List Notice) : List Notice :=
  notices.filter fun n => decide (n.sequence ≤ cutoff) && !(matchingPaths n.correction r).isEmpty

theorem later_notice_preserves_history (r : Receipt) (cutoff : Nat) (ns : List Notice)
    (later : Notice) (future : cutoff < later.sequence) :
    reasonsAt r cutoff (ns ++ [later]) = reasonsAt r cutoff ns := by
  simp [reasonsAt, Nat.not_le_of_gt future]

end AssuranceRuntime.CaseHistory
