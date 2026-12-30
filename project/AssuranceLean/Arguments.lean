import AssuranceLean.Knowledge

set_option warningAsError true
namespace Assurance.Arguments
open Knowledge Revalidation

/-- The host binds these versioned keys and pins to one immutable, scoped manifest. -/
structure Argument where
  name : String
  premises : List Pin
  parents : List String
  guards : List Pin
  deriving Lean.FromJson

structure Claim where
  name : String
  arguments : List Argument
  defeaters : List Pin
  mapping : Pin
  coverage : Pin
  review : Pin
  deriving Lean.FromJson

def fits (s : Snapshot) (known : List String) (a : Argument) : Bool :=
  (!a.premises.isEmpty || !a.parents.isEmpty) &&
  a.premises.all (fun p => s.lookup p == .supported) &&
  a.parents.all (fun k => decide (k ∈ known)) &&
  a.guards.all (fun p => s.lookup p == .supported)

def fires (s : Snapshot) (known : List String) (a : Argument) : Bool :=
  a.guards.isEmpty && fits s known a

def adverse (s : Snapshot) (p : Pin) : Bool :=
  s.lookup p == .supported || s.lookup p == .conflicting

def clear (s : Snapshot) (c : Claim) : Bool :=
  !(c.defeaters.any (adverse s)) && current s [c.mapping, c.coverage]

def supported (s : Snapshot) (known : List String) (c : Claim) : Bool :=
  clear s c && c.arguments.any (fires s known)

/-- Synchronous positive rounds. The empty starting set cannot bootstrap a cycle. -/
def derive (s : Snapshot) (graph : List Claim) : Nat → List String
  | 0 => []
  | n + 1 =>
    let known := derive s graph n
    (graph.filter (supported s known)).map Claim.name

/-- A requested conclusion may not be a premise of its own explanation. -/
def grounds (s : Snapshot) (graph : List Claim) (c : Claim) : List String :=
  derive s (graph.filter (fun other => other.name != c.name)) graph.length

def reviewReady (s : Snapshot) (known : List String) (c : Claim) : Bool :=
  supported s known c && s.lookup c.review == .supported

theorem fires_iff (s : Snapshot) (known : List String) (a : Argument) :
    fires s known a = true ↔ a.guards = [] ∧
      (a.premises ≠ [] ∨ a.parents ≠ []) ∧
      (∀ p ∈ a.premises, s.lookup p = .supported) ∧
      (∀ k ∈ a.parents, k ∈ known) := by
  by_cases h : a.guards = [] <;> simp [fires, fits, h, and_assoc]

theorem supported_iff_route (s : Snapshot) (known : List String) (c : Claim) :
    supported s known c = true ↔ clear s c = true ∧
      ∃ a ∈ c.arguments, fires s known a = true := by
  simp [supported]

theorem alternative (s : Snapshot) (known : List String) (c : Claim)
    (ok : clear s c = true) (a : Argument) (mem : a ∈ c.arguments)
    (valid : fires s known a = true) : supported s known c = true :=
  (supported_iff_route ..).mpr ⟨ok, a, mem, valid⟩

theorem veto (s : Snapshot) (known : List String) (c : Claim) (p : Pin)
    (mem : p ∈ c.defeaters) (hit : adverse s p = true) : reviewReady s known c = false := by
  have h : c.defeaters.any (adverse s) = true := List.any_eq_true.mpr ⟨p, mem, hit⟩
  simp [reviewReady, supported, clear, h]

theorem review_needs_all (s : Snapshot) (known : List String) (c : Claim)
    (h : reviewReady s known c = true) :
    s.lookup c.mapping = .supported ∧ s.lookup c.coverage = .supported ∧
    s.lookup c.review = .supported := by
  simp [reviewReady, supported, clear, current] at h
  exact ⟨h.1.1.2.1, h.1.1.2.2, h.2⟩

/-- Logical finite proof trees, independent of the evaluator's iteration bound. -/
inductive Grounded (s : Snapshot) (graph : List Claim) : String → Prop where
  | step (c : Claim) (member : c ∈ graph) (ok : clear s c = true)
      (a : Argument) (route : a ∈ c.arguments) (unconditional : a.guards = [])
      (seed : a.premises ≠ [] ∨ a.parents ≠ [])
      (observed : ∀ p ∈ a.premises, s.lookup p = .supported)
      (children : ∀ k ∈ a.parents, Grounded s graph k) : Grounded s graph c.name

theorem finite_derivation (s : Snapshot) (graph : List Claim) (n : Nat) (k : String)
    (h : k ∈ derive s graph n) : Grounded s graph k := by
  induction n generalizing k with
  | zero => simp [derive] at h
  | succ n ih =>
    obtain ⟨c, mem, rfl⟩ := List.mem_map.mp h
    obtain ⟨member, ok⟩ := List.mem_filter.mp mem
    obtain ⟨clearC, a, route, fire⟩ := (supported_iff_route ..).mp ok
    obtain ⟨guard, seed, obs, deps⟩ := (fires_iff ..).mp fire
    exact .step c member clearC a route guard seed obs (fun p hp => ih p (deps p hp))

/-- Every route into this component requires another member. Even a local observation
    attached to a cyclic route cannot substitute for that required parent. -/
theorem seedless (s : Snapshot) (graph : List Claim) (component : String → Prop)
    (closed : ∀ c ∈ graph, component c.name → ∀ a ∈ c.arguments, ∃ k ∈ a.parents, component k)
    (n : Nat) (k : String) (inside : component k) : k ∉ derive s graph n := by
  induction n generalizing k with
  | zero => simp [derive]
  | succ n ih =>
    intro h
    obtain ⟨c, mem, rfl⟩ := List.mem_map.mp h
    obtain ⟨member, ok⟩ := List.mem_filter.mp mem
    obtain ⟨_, a, route, fire⟩ := (supported_iff_route ..).mp ok
    obtain ⟨p, hp, within⟩ := closed c member inside a route
    exact ih p within (((fires_iff ..).mp fire).2.2.2 p hp)

theorem weaken (s : Snapshot) (g graph : List Claim) (subset : ∀ c ∈ g, c ∈ graph)
    (k : String) (h : Grounded s g k) : Grounded s graph k := by
  induction h with
  | step c mem ok a route guard seed observed _ ih =>
    exact .step c (subset c mem) ok a route guard seed observed ih

/-- A native positive review has a finite proof tree in its own graph. -/
theorem ready_grounded (s : Snapshot) (graph : List Claim) (c : Claim) (member : c ∈ graph)
    (h : reviewReady s (grounds s graph c) c = true) : Grounded s graph c.name := by
  simp only [reviewReady, Bool.and_eq_true] at h
  obtain ⟨ok, a, route, fire⟩ := (supported_iff_route ..).mp h.1
  obtain ⟨guard, seed, obs, deps⟩ := (fires_iff ..).mp fire
  refine .step c member ok a route guard seed obs ?_
  intro k hk
  have tree := finite_derivation s (graph.filter (fun other => other.name != c.name))
    graph.length k (deps k hk)
  exact weaken s _ graph (fun _ hm => (List.mem_filter.mp hm).1) k tree

end Assurance.Arguments
