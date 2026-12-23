import AssuranceLean.RequirementDiscovery

set_option warningAsError true
namespace Assurance.RequirementGeneration

/-- Retain implementation sites that reject at least one change in inputs
which also changes the contract's decision from accept to refuse. -/
def generate {S I : Type} (sites : List S) (baseline : I) (neighbors : List I)
    (contract : I → Bool) (test : S → I → Bool) : List S :=
  sites.filter fun s => contract baseline && test s baseline &&
    neighbors.any fun i => !contract i && !test s i

theorem origin {S I : Type} {sites : List S} {baseline : I} {neighbors : List I}
    {contract : I → Bool} {test : S → I → Bool} {s : S}
    (h : s ∈ generate sites baseline neighbors contract test) :
    s ∈ sites ∧ contract baseline = true ∧ test s baseline = true ∧
    ∃ i ∈ neighbors, contract i = false ∧ test s i = false := by
  simpa only [generate, List.mem_filter, Bool.and_eq_true, List.any_eq_true,
    Bool.not_eq_true', and_assoc] using h

variable {S E : Type} [DecidableEq E]

def unique : List E → List E
  | [] => []
  | e :: es => if e ∈ es then unique es else e :: unique es

theorem member {e : E} {xs : List E} : e ∈ unique xs ↔ e ∈ xs := by
  induction xs with
  | nil => simp [unique]
  | cons x xs ih => rw [unique]; split <;> simp [ih] <;> grind

theorem nodup (xs : List E) : (unique xs).Nodup := by
  induction xs with
  | nil => simp [unique]
  | cons x xs ih => rw [unique]; split <;> simp_all [member]

def needs (repairs : S → Option E) (changes : List S) :=
  unique (changes.filterMap repairs)

/-- A witness forces each listed backup. A correct patch consisting of
exactly those backups is minimum for any collection of requirements. -/
theorem minimum (ok : S → List E → Prop) (repairs : S → Option E)
    (changes : List S)
    (exactly : ∀ s ∈ changes, ∀ edits, ok s edits ↔ ∀ e, repairs s = some e → e ∈ edits) :
    (∀ s ∈ changes, ok s (needs repairs changes)) ∧
    ∀ edits, (∀ s ∈ changes, ok s edits) → (needs repairs changes).length ≤ edits.length := by
  constructor
  · intro s hs
    apply (exactly s hs _).mpr
    intro e he
    exact member.mpr (List.mem_filterMap.mpr ⟨s, hs, he⟩)
  · intro edits good
    apply List.Nodup.length_le_of_subset (nodup _)
    intro e he
    obtain ⟨s, hs, h⟩ := List.mem_filterMap.mp (member.mp he)
    exact (exactly s hs _).mp (good s hs) e h

end Assurance.RequirementGeneration
