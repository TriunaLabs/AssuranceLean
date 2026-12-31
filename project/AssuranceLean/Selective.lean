import AssuranceLean.Arguments

set_option warningAsError true
namespace Assurance.Selective
open Knowledge Arguments Revalidation

/-- Footprint of one expanded claim. The host must register every collection selector
    and materialize its members before comparing claim shapes. -/
structure Quiet (s t : Snapshot) (keep : String → Prop) (c : Claim) : Prop where
  mapping : s.lookup c.mapping = t.lookup c.mapping
  coverage : s.lookup c.coverage = t.lookup c.coverage
  review : s.lookup c.review = t.lookup c.review
  veto : ∀ p ∈ c.defeaters, s.lookup p = t.lookup p
  inputs : ∀ a ∈ c.arguments, ∀ p ∈ a.premises ++ a.guards, s.lookup p = t.lookup p
  parents : ∀ a ∈ c.arguments, ∀ k ∈ a.parents, keep k

/-- Kept keys have identical expanded definitions and no changed or unregistered reads.
    The other keys may acquire or lose dependencies. -/
structure Frame (s t : Snapshot) (keep : String → Prop) (old new : List Claim) : Prop where
  same : ∀ c : Claim, keep c.name → (c ∈ old ↔ c ∈ new)
  quiet : ∀ c ∈ old, keep c.name → Quiet s t keep c

/-- Reachability uses both topologies, so removing the last edge cannot hide a consumer. -/
inductive Impact (old new : List Claim) (seed : String → Prop) : String → Prop where
  | changed (k : String) (cause : seed k) : Impact old new seed k
  | uses (c : Claim) (present : c ∈ old ∨ c ∈ new)
      (a : Argument) (route : a ∈ c.arguments) (p : String) (dep : p ∈ a.parents)
      (affected : Impact old new seed p) : Impact old new seed c.name

theorem retained_parents (old new : List Claim) (seed : String → Prop) (c : Claim)
    (present : c ∈ old ∨ c ∈ new) (unchanged : ¬ Impact old new seed c.name) :
    ∀ a ∈ c.arguments, ∀ p ∈ a.parents, ¬ Impact old new seed p :=
  fun a ha p hp hit => unchanged (.uses c present a ha p hp hit)

variable {s t : Snapshot} {keep : String → Prop} {old new : List Claim} {c : Claim}
  {left right : List String}

theorem route_stable (q : Quiet s t keep c)
    (known : ∀ k, keep k → (k ∈ left ↔ k ∈ right)) (a : Argument) (ha : a ∈ c.arguments) :
    fires s left a = fires t right a := by
  apply Bool.eq_iff_iff.mpr
  rw [fires_iff, fires_iff]
  have obs : (∀ p ∈ a.premises, s.lookup p = .supported) ↔
      ∀ p ∈ a.premises, t.lookup p = .supported :=
    forall_congr' fun p => forall_congr' fun hp => by
      rw [q.inputs a ha p (List.mem_append_left _ hp)]
  have deps : (∀ k ∈ a.parents, k ∈ left) ↔ ∀ k ∈ a.parents, k ∈ right :=
    forall_congr' fun k => forall_congr' fun hk => known k (q.parents a ha k hk)
  rw [obs, deps]

theorem local_stable (q : Quiet s t keep c)
    (known : ∀ k, keep k → (k ∈ left ↔ k ∈ right)) :
    supported s left c = supported t right c := by
  have clearEq : clear s c = clear t c := by
    have blockers : c.defeaters.any (adverse s) = c.defeaters.any (adverse t) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true]
      exact exists_congr fun p => and_congr_right fun hp => by rw [adverse, adverse, q.veto p hp]
    simp [clear, blockers, current, q.mapping, q.coverage]
  apply Bool.eq_iff_iff.mpr
  rw [supported_iff_route, supported_iff_route, clearEq]
  exact and_congr_right fun _ => exists_congr fun a =>
    and_congr_right fun ha => by rw [route_stable q known a ha]

/-- K-04. Induction is on the number of grounding rounds, so cycles are allowed. -/
theorem rounds (frame : Frame s t keep old new) (n : Nat) :
    ∀ k, keep k → (k ∈ derive s old n ↔ k ∈ derive t new n) := by
  induction n with
  | zero => simp [derive]
  | succ n ih =>
    intro k hk
    simp only [derive, List.mem_map, List.mem_filter]
    constructor
    · rintro ⟨x, ⟨hx, ok⟩, rfl⟩
      exact ⟨x, ⟨(frame.same x hk).mp hx,
        (local_stable (frame.quiet x hx hk) ih).symm.trans ok⟩, rfl⟩
    · rintro ⟨x, ⟨hx, ok⟩, rfl⟩
      have mem := (frame.same x hk).mpr hx
      exact ⟨x, ⟨mem, (local_stable (frame.quiet x mem hk) ih).trans ok⟩, rfl⟩

def verdict (s : Snapshot) (graph : List Claim) (c : Claim) : Bool × List String :=
  let known := grounds s graph c
  (reviewReady s known c, (c.arguments.filter (fires s known)).map Argument.name)

theorem preserve (frame : Frame s t keep old new) (size : old.length = new.length)
    (mem : c ∈ new) (hk : keep c.name) : verdict s old c = verdict t new c := by
  have q := frame.quiet c ((frame.same c hk).mpr mem) hk
  let other := fun x : Claim => x.name != c.name
  have sub : Frame s t keep (old.filter other) (new.filter other) := by
    constructor
    · intro x hx
      rw [List.mem_filter, List.mem_filter, frame.same x hx]
    · intro x hx h
      exact frame.quiet x (List.mem_filter.mp hx).1 h
  have known : ∀ k, keep k → (k ∈ grounds s old c ↔ k ∈ grounds t new c) := by
    unfold grounds
    rw [size]
    exact rounds sub new.length
  have sameRoutes : c.arguments.filter (fires s (grounds s old c)) =
      c.arguments.filter (fires t (grounds t new c)) :=
    List.filter_congr fun a ha => route_stable q known a ha
  simp only [verdict, reviewReady, local_stable q known, q.review, sameRoutes]

/-- K-05 for fixed-size positive graphs with fully registered footprints. -/
theorem incremental_eq_full (frame : Frame s t keep old new) (size : old.length = new.length)
    [DecidablePred keep] (cache : Claim → Bool × List String)
    (valid : ∀ c ∈ old, keep c.name → cache c = verdict s old c) :
    (new.map fun c => if keep c.name then cache c else verdict t new c) = new.map (verdict t new) := by
  apply List.map_congr_left
  intro x hx
  by_cases h : keep x.name
  · simp [h, valid x ((frame.same x h).mpr hx) h, preserve frame size hx h]
  · simp [h]

/-- A sound set of change seeds is sufficient. Only local reads and claim definitions
    have to be compared by the host. Closure supplies the parent condition. -/
theorem selective_replay (seed : String → Prop)
    (same : ∀ c : Claim, ¬seed c.name → (c ∈ old ↔ c ∈ new))
    (reads : ∀ c ∈ old, ¬seed c.name → Quiet s t (fun _ => True) c)
    (size : old.length = new.length) [DecidablePred (fun k => ¬ Impact old new seed k)] :
    (new.map fun c => if ¬ Impact old new seed c.name then verdict s old c else verdict t new c) =
      new.map (verdict t new) := by
  have frame : Frame s t (fun k => ¬ Impact old new seed k) old new := by
    constructor
    · exact fun x h => same x fun cause => h (.changed _ cause)
    · intro x hx h
      have q := reads x hx fun cause => h (.changed _ cause)
      exact ⟨q.mapping, q.coverage, q.review, q.veto, q.inputs, retained_parents old new seed x (.inl hx) h⟩
  exact incremental_eq_full frame size (verdict s old) (fun _ _ _ => rfl)

structure Lease where
  generation : Nat
  cursor : Nat
  attempt : Nat
  head : String
  deriving DecidableEq

def publish (job current : Lease) (now deadline : Nat) : Nat :=
  if job = current ∧ now < deadline ∧ current.cursor < current.generation
  then current.cursor + 1 else current.cursor

theorem fence (job current : Lease) (now deadline : Nat)
    (stale : job ≠ current ∨ deadline ≤ now) :
    publish job current now deadline = current.cursor := by
  unfold publish
  split <;> simp_all <;> omega

theorem pending_range (job current : Lease) (now deadline : Nat)
    (pending : current.cursor < current.generation) :
    current.cursor ≤ publish job current now deadline ∧
      publish job current now deadline ≤ current.cursor + 1 ∧
      publish job current now deadline ≤ current.generation := by
  unfold publish
  split <;> omega

end Assurance.Selective
