import AssuranceLean.Revalidation

set_option warningAsError true

namespace Assurance.Revalidation.Resolution

/-- The host authenticates the journal, review signature, policy and open episode. -/
structure Request where
  opened : Nat
  cutoff : Nat
  atTime : Nat
  facts : List Fact
  original : List (List Pin)
  remedy : List (List Pin)
  pending : List String
  approved : Bool
  deriving Lean.FromJson

def fresh (q : Request) (p : Pin) : Bool :=
  (visible p q.cutoff q.facts).any fun f =>
    decide (q.opened < f.seq) && active q.atTime .support f

/-- Old positive records cannot discharge follow-up obligations. All vetoes still apply. -/
def followUp (q : Request) (p : Pin) : Status :=
  match status p q.cutoff q.atTime q.facts with
  | .supported => if fresh q p then .supported else .missing
  | s => s

def baseRows (q : Request) :=
  q.original.map fun g => g.map fun p => status p q.cutoff q.atTime q.facts

def remedyRows (q : Request) :=
  q.remedy.map fun g => g.map (followUp q)

def eligible (q : Request) : Bool :=
  decide (q.opened < q.cutoff) && ready (baseRows q) && ready (remedyRows q) && q.pending.isEmpty

def close (q : Request) : Bool := eligible q && q.approved

theorem followUp_iff (q : Request) (p : Pin) :
    followUp q p = .supported ↔ status p q.cutoff q.atTime q.facts = .supported ∧
      ∃ f ∈ visible p q.cutoff q.facts, q.opened < f.seq ∧ f.kind = .support ∧
        f.start ≤ q.atTime ∧ q.atTime < f.expiry := by
  unfold followUp
  cases status p q.cutoff q.atTime q.facts <;>
    simp [fresh, List.any_eq_true, active]

theorem close_iff (q : Request) :
    close q = true ↔ q.opened < q.cutoff ∧ ready (baseRows q) = true ∧
      ready (remedyRows q) = true ∧ q.pending = [] ∧ q.approved = true := by
  simp [close, eligible, and_assoc]

theorem every_remedy (q : Request) (ok : close q = true) (g : List Pin) (member : g ∈ q.remedy) :
    (∃ p ∈ g, status p q.cutoff q.atTime q.facts = .supported ∧
      ∃ f ∈ visible p q.cutoff q.facts, q.opened < f.seq ∧ f.kind = .support ∧
        f.start ≤ q.atTime ∧ q.atTime < f.expiry) ∧
    (∀ p ∈ g, status p q.cutoff q.atTime q.facts ≠ .conflicting) := by
  have rows := (ready_iff _).mp ((close_iff q).mp ok).2.2.1
  obtain ⟨pos, safe⟩ := rows.2 (g.map (followUp q)) (List.mem_map_of_mem member)
  obtain ⟨p, hp, hs⟩ := List.mem_map.mp pos
  refine ⟨⟨p, hp, (followUp_iff q p).mp hs⟩, ?_⟩
  intro r hr h
  exact safe (List.mem_map.mpr ⟨r, hr, by simp [followUp, h]⟩)

end Assurance.Revalidation.Resolution
