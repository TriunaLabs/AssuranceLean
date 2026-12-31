import AssuranceLean.Arguments

set_option warningAsError true
namespace Assurance.Countermodel

inductive Formula (α : Type) where
  | atom (key : α)
  | neg (p : Formula α)
  | conj (p q : Formula α)
  | disj (p q : Formula α)

abbrev Model (α : Type) := α → Bool

def Formula.eval (v : Model α) : Formula α → Bool
  | .atom key => v key
  | .neg p => !(p.eval v)
  | .conj p q => p.eval v && q.eval v
  | .disj p q => p.eval v || q.eval v

structure Query (α : Type) where
  premises : List (Formula α)
  conclusion : Formula α

def Query.accepts (q : Query α) (v : Model α) : Bool :=
  q.premises.all (Formula.eval v)

def Query.refutes (q : Query α) (v : Model α) : Bool :=
  q.accepts v && !(q.conclusion.eval v)

theorem refutes_iff (q : Query α) (v : Model α) :
    q.refutes v = true ↔ (∀ p ∈ q.premises, p.eval v = true) ∧ q.conclusion.eval v = false := by
  simp [Query.refutes, Query.accepts]

variable [DecidableEq α]

def assign (a : α) (b : Bool) (v : Model α) : Model α :=
  fun x => if x = a then b else v x

def enumerate : List α → List (Model α)
  | [] => [fun _ => false]
  | a :: xs =>
    let tail := enumerate xs
    tail.map (assign a false) ++ tail.map (assign a true)

theorem covers (xs : List α) (v : Model α) :
    ∃ w ∈ enumerate xs, ∀ x ∈ xs, w x = v x := by
  induction xs with
  | nil => exact ⟨fun _ => false, by simp [enumerate], by simp⟩
  | cons a xs ih =>
    obtain ⟨w, mem, agrees⟩ := ih
    refine ⟨assign a (v a) w, ?_, ?_⟩
    · simp only [enumerate, List.mem_append, List.mem_map]
      cases v a
      · exact .inl ⟨w, mem, rfl⟩
      · exact .inr ⟨w, mem, rfl⟩
    · intro x hx
      by_cases same : x = a
      · simp [assign, same]
      · simpa [assign, same] using agrees x ((List.mem_cons.mp hx).resolve_left same)

structure Domain (α : Type) where
  keys : List α
  distinct : keys.Nodup
  exhaustive : ∀ a, a ∈ keys

theorem represented (d : Domain α) (v : Model α) : v ∈ enumerate d.keys := by
  obtain ⟨w, mem, agrees⟩ := covers d.keys v
  have eq : w = v := funext fun x => agrees x (d.exhaustive x)
  exact eq ▸ mem

def search (q : Query α) (rows : List (Model α)) := rows.filter q.refutes

omit [DecidableEq α] in
theorem search_iff (q : Query α) (rows : List (Model α)) (v : Model α) :
    v ∈ search q rows ↔ v ∈ rows ∧ (∀ p ∈ q.premises, p.eval v = true) ∧
      q.conclusion.eval v = false := by
  simp only [search, List.mem_filter, refutes_iff]

/-- Completeness requires the entire enumerated domain. A truncated search has no such rule. -/
theorem exhaustive_iff (d : Domain α) (q : Query α) (v : Model α) :
    v ∈ search q (enumerate d.keys) ↔
      (∀ p ∈ q.premises, p.eval v = true) ∧ q.conclusion.eval v = false := by
  rw [search_iff, and_iff_right (represented d v)]

theorem entails_iff (d : Domain α) (q : Query α) :
    search q (enumerate d.keys) = [] ↔
      ∀ v, (∀ p ∈ q.premises, p.eval v = true) → q.conclusion.eval v = true := by
  constructor
  · intro empty v hv
    cases h : q.conclusion.eval v with
    | true => rfl
    | false =>
      have bad := (exhaustive_iff d q v).mpr ⟨hv, h⟩
      simp [empty] at bad
  · intro valid
    cases e : search q (enumerate d.keys) with
    | nil => rfl
    | cons v vs =>
      have h := (exhaustive_iff d q v).mp (by rw [e]; simp)
      exact False.elim (Bool.false_ne_true (h.2.symm.trans (valid v h.1)))

def cost (d : Domain α) (v : Model α) := d.keys.countP v

def checkMinimum (d : Domain α) (q : Query α) (v : Model α) : Bool :=
  q.refutes v && (search q (enumerate d.keys)).all (fun w => decide (cost d v ≤ cost d w))

theorem minimum_iff (d : Domain α) (q : Query α) (v : Model α) :
    checkMinimum d q v = true ↔ q.refutes v = true ∧
      ∀ w, q.refutes w = true → cost d v ≤ cost d w := by
  simp only [checkMinimum, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    exhaustive_iff, refutes_iff]

end Assurance.Countermodel
