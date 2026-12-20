import AssuranceLean.Revalidation

set_option warningAsError true
namespace Assurance.Revalidation.Obligations

structure Node where
  name : String
  groups : List (List Pin)
  parents : List String
  mentions : List String
  deriving Lean.FromJson

structure Path where
  route : List String
  group : List Pin
  deriving Lean.ToJson, DecidableEq

/-- The host rejects unknown edges and cycles. A simple path visits at most graph.length nodes. -/
def paths (graph : List Node) : Nat → String → List Path
  | 0, _ => []
  | depth + 1, name =>
    match graph.find? (·.name == name) with
    | none => []
    | some node =>
      (node.groups.map fun group => ⟨[name], group⟩) ++
      node.parents.flatMap fun parent =>
        (paths graph depth parent).map fun p => ⟨name :: p.route, p.group⟩

structure Snapshot where
  graph : List Node
  facts : List Fact
  cutoff : Nat
  atTime : Nat
  catalog : List Pin
  deriving Lean.FromJson

def sameStream (p c : Pin) : Prop :=
  p.workspace = c.workspace ∧ p.profile = c.profile ∧ p.subject = c.subject ∧
  p.predicate = c.predicate ∧ p.source = c.source

instance (p c : Pin) : Decidable (sameStream p c) := by unfold sameStream; infer_instance

/-- A reinspection is distinct from the original revision. It cannot replace the original gate. -/
def matchesGroup (g : List Pin) (c : Pin) : Bool :=
  g.any (fun p => decide (sameStream p c)) &&
  g.all fun p => decide (sameStream p c → p.revision < c.revision ∧ p.artifact ≠ c.artifact)

def failed (s : Snapshot) (p : Path) : Bool :=
  !satisfied (p.group.map fun pin => status pin s.cutoff s.atTime s.facts)

structure Duty where
  path : Path
  options : List Pin
  deriving Lean.ToJson, DecidableEq

def derive (s : Snapshot) (name : String) : List Duty :=
  ((paths s.graph s.graph.length name).filter (failed s)).map fun path =>
    ⟨path, s.catalog.filter (matchesGroup path.group)⟩

theorem paths_iff (graph : List Node) (d : Nat) (name : String) (node : Node)
    (found : graph.find? (·.name == name) = some node) (p : Path) :
    p ∈ paths graph (d+1) name ↔
      (∃ g ∈ node.groups, p = ⟨[name], g⟩) ∨
      ∃ parent ∈ node.parents, ∃ q ∈ paths graph d parent, p = ⟨name :: q.route, q.group⟩ := by
  simp only [paths, found, List.mem_append, List.mem_map, List.mem_flatMap]
  grind

theorem derive_iff (s : Snapshot) (name : String) (duty : Duty) :
    duty ∈ derive s name ↔
      duty.path ∈ paths s.graph s.graph.length name ∧
      satisfied (duty.path.group.map fun p => status p s.cutoff s.atTime s.facts) = false ∧
      duty.options = s.catalog.filter (matchesGroup duty.path.group) := by
  simp only [derive, List.mem_map, List.mem_filter, failed, Bool.not_eq_true']
  constructor
  · rintro ⟨path, ⟨member, failure⟩, rfl⟩
    exact ⟨member, failure, rfl⟩
  · rintro ⟨member, failure, same⟩
    exact ⟨duty.path, ⟨member, failure⟩, by rw [← same]⟩

theorem option_iff (s : Snapshot) (name : String) (duty : Duty)
    (known : duty ∈ derive s name) (c : Pin) :
    c ∈ duty.options ↔ c ∈ s.catalog ∧ (∃ p ∈ duty.path.group, sameStream p c) ∧
      ∀ p ∈ duty.path.group, sameStream p c → p.revision < c.revision ∧ p.artifact ≠ c.artifact := by
  rw [((derive_iff s name duty).mp known).2.2]
  simp only [List.mem_filter, matchesGroup, Bool.and_eq_true, List.any_eq_true,
             List.all_eq_true, decide_eq_true_eq]

theorem no_failure_iff (s : Snapshot) (name : String) :
    derive s name = [] ↔ ∀ p ∈ paths s.graph s.graph.length name,
      satisfied (p.group.map fun pin => status pin s.cutoff s.atTime s.facts) = true := by
  simp [derive, List.filter_eq_nil_iff, failed]

end Assurance.Revalidation.Obligations
