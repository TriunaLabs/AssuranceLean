import AssuranceLean.Concurrent
import Tests.TemporalAdequacy

set_option warningAsError true
set_option maxHeartbeats 8000000
open Assurance Assurance.StateGraph.Concurrent ClaimExamples
open Temporal (Snapshot Phase Event eligible supported)

namespace ConcurrentReview

inductive Actor where
  | alice | bob
  deriving DecidableEq, Lean.ToJson

inductive Op where
  | read (actor : Actor)
  | commit (actor : Actor)
  | publish (event : Event)
  | notify
  deriving DecidableEq, Lean.ToJson

inductive Rule where
  | revision | once | atomicReopen | recheck
  deriving DecidableEq, Lean.ToJson

def choices := [Rule.revision, .once, .atomicReopen, .recheck]

/-- One review episode. Each reviewer has a private copy of the revision
observed while the ticket was pending. Writes count irreversible receipts. -/
structure Model where
  data : Snapshot
  phase : Phase := .pending
  revision : Nat := 0
  localCopy : Actor → Option Nat := fun _ => none
  writes : Nat := 0
  stale : Bool := false

def initial (c : Claim) : Model :=
  { data := ⟨⟨some ⟨1, c.expected.1⟩, some ⟨1, c.expected.2⟩⟩, 16⟩ }

def copy (s : Model) (a : Actor) (v : Option Nat) : Model :=
  {s with localCopy := fun b => if b = a then v else s.localCopy b}

def readTicket (c : Claim) (s : Model) (a : Actor) : Model :=
  copy s a (if s.phase = .pending ∧ eligible c s.data then some s.revision else none)

/-- Each enabled check shares the indivisible write step. Rejected attempts
consume the local copy and issue no receipt. -/
def commit (c : Claim) (rs : List Rule) (s : Model) (a : Actor) : Model :=
  let cleared := copy s a none
  match s.localCopy a with
  | none => cleared
  | some v =>
    if (!rs.contains .revision || v == s.revision) &&
       (!rs.contains .once || s.writes == 0) &&
       (!rs.contains .recheck || eligible c s.data) then
      { cleared with phase := .approved, writes := s.writes + 1,
                     stale := s.stale || v != s.revision }
    else cleared

def refresh (c : Claim) (s : Model) : Model :=
  if eligible c s.data then s else {s with phase := .reopened}

def publish (c : Claim) (rs : List Rule) (s : Model) (d : Snapshot) : Model :=
  let updated := { s with data := d, revision := s.revision + 1 }
  if rs.contains .atomicReopen then refresh c updated else updated

def step (c : Claim) (rs : List Rule) (s : Model) : Op → Option Model
  | .read a => some (readTicket c s a)
  | .commit a => some (commit c rs s a)
  | .notify => some (refresh c s)
  | .publish e => (Temporal.change c s.data e).map (publish c rs s)

def changes := [Event.correctFirst, .correctSecond, .reassign, .withdraw, .deadline]
def reviewer (a : Actor) := [Op.read a, .commit a]
def writers : List (List Op) :=
  [[]] ++ changes.map (fun e => [.publish e, .notify]) ++
    [[.publish .withdraw, .notify, .publish .second]]

def runs (writer : List Op) := schedules [reviewer .alice, reviewer .bob, writer]
def work := writers.flatMap runs

def graph (c : Claim) (rs : List Rule) : StateGraph Model Op :=
  ⟨initial c, reviewer .alice ++ reviewer .bob ++ writers.flatten.eraseDups, step c rs⟩

def unsupported (c : Claim) (s : Model) := decide (s.phase = .approved) && !supported c s.data
def bad (c : Claim) (s : Model) := unsupported c s || s.stale || decide (1 < s.writes)
def success (c : Claim) (s : Model) :=
  decide (s.phase = .approved) && supported c s.data && s.writes == 1

def solutions (c : Claim) :=
  minima (graph c) choices (bad c) (success c) work (runs [])

def failures (c : Claim) (rs : List Rule) :=
  work.filter fun es => !safe (graph c rs) (bad c) es

def selected := [Rule.revision, .once, .atomicReopen]

/-- An unconsumed copy can be old. If its revision matches, the evidence
must still pass the operational gate. -/
def Usable (c : Claim) (s : Model) (n : Nat) :=
  n ≤ s.revision ∧ (n = s.revision → eligible c s.data = true)

structure Valid (c : Claim) (s : Model) : Prop where
  current : s.phase = .approved → eligible c s.data = true
  fresh : s.stale = false
  unique : s.writes ≤ 1
  held : ∀ a n, s.localCopy a = some n → Usable c s n

variable {c : Claim} {s : Model}

theorem Valid.store (h : Valid c s) (a : Actor) (v : Option Nat)
    (ok : ∀ n, v = some n → Usable c s n) : Valid c (copy s a v) := by
  refine ⟨h.current, h.fresh, h.unique, ?_⟩
  intro b n hv
  by_cases same : b = a
  · exact ok n (by simpa [copy, same] using hv)
  · exact h.held b n (by simpa [copy, same] using hv)

theorem Valid.read (h : Valid c s) (a : Actor) : Valid c (readTicket c s a) := by
  apply h.store
  intro n hv
  split at hv
  · rename_i ready
    cases hv
    exact ⟨Nat.le_refl _, fun _ => ready.2⟩
  · contradiction

theorem Valid.write (h : Valid c s) (a : Actor) : Valid c (commit c selected s a) := by
  have cleared := h.store a none (by simp)
  cases hv : s.localCopy a with
  | none => simpa only [commit, hv] using cleared
  | some n =>
    simp only [commit, hv]
    split
    · rename_i ok
      simp [selected] at ok
      refine ⟨fun _ => (h.held a n hv).2 ok.1, ?_, ?_, cleared.held⟩
      · simp [h.fresh, ok.1]
      · simp [ok.2]
    · exact cleared

theorem Valid.notice (h : Valid c s) : Valid c (refresh c s) := by
  unfold refresh
  split
  · exact h
  · exact ⟨by simp, h.fresh, h.unique, h.held⟩

theorem Valid.update (h : Valid c s) (d : Snapshot) : Valid c (publish c selected s d) := by
  let t := {s with data := d, revision := s.revision + 1}
  have held : ∀ a n, t.localCopy a = some n → Usable c t n := by
    intro a n hv
    have old := (h.held a n hv).1
    simp only [Usable, t]
    omega
  change Valid c (refresh c t)
  unfold refresh
  split
  · rename_i ok
    exact ⟨fun _ => ok, h.fresh, h.unique, held⟩
  · exact ⟨by simp, h.fresh, h.unique, held⟩

theorem preserve (c : Claim) (s : Model) (op : Op) (t : Model) (h : Valid c s)
    (ok : step c selected s op = some t) : Valid c t := by
  cases op with
  | read a => cases ok; exact h.read a
  | commit a => cases ok; exact h.write a
  | notify => cases ok; exact h.notice
  | publish e =>
    obtain ⟨d, _, rfl⟩ := Option.map_eq_some_iff.mp ok
    exact h.update d

theorem always_safe (c : Claim) (gate : ∀ d, eligible c d = supported c d)
    (es : List Op) (t : Model) (ok : (graph c selected).replay es = some t) :
    bad c t = false := by
  have init : Valid c (graph c selected).initial :=
    ⟨by simp [graph, initial], rfl, by simp [graph, initial], by simp [graph, initial]⟩
  have h := (graph c selected).invariant (Valid c) init (preserve c) es t ok
  have current : t.phase = .approved → supported c t.data = true := by
    rw [← gate]
    exact h.current
  by_cases active : t.phase = .approved
  · simp [bad, unsupported, active, current active, h.fresh, h.unique]
  · simp [bad, unsupported, active, h.fresh, h.unique]

def supportOnly (c : Claim) :=
  minima (graph c) choices (unsupported c) (fun s => decide (s.phase = .approved)) work (runs [])

def witness (c : Claim) (r : Rule) :=
  work.find? fun es => !safe (graph c (choices.erase r)) (bad c) es

/-- Enumerate without assuming a repair. The equalities below are regression
checks on the returned sets, never inputs to the search. -/
def alternatives := [[Rule.atomicReopen, .recheck], [.revision, .atomicReopen]]

theorem research_solution : solutions research = [selected] := by decide +kernel
theorem prior_solution : solutions priorUse = [selected] := by decide +kernel
theorem research_support : supportOnly research = alternatives := by decide +kernel
theorem prior_support : supportOnly priorUse = alternatives := by decide +kernel

def checked (c : Claim) : Bool :=
  work.length == 666 && (failures c []).length == 424 &&
  work.all (fun es => ((graph c []).replay es).isSome) &&
  selected.all fun r => (witness c r).any fun es =>
    let weak := graph c (choices.erase r)
    (weak.replay es).isSome && (weak.trace es).any (fun t => t.any (bad c)) &&
      safe (graph c selected) (bad c) es

theorem research_checked : checked research = true := by decide +kernel
theorem prior_checked : checked priorUse = true := by decide +kernel

theorem discovered_safe (c : Claim) (profile : c = research ∨ c = priorUse)
    (rs : List Rule) (found : rs ∈ solutions c) (es : List Op) (t : Model)
    (ok : (graph c rs).replay es = some t) : bad c t = false := by
  rcases profile with rfl | rfl
  · rw [research_solution, List.mem_singleton] at found
    subst rs
    exact always_safe _ Temporal.research_gate _ _ ok
  · rw [prior_solution, List.mem_singleton] at found
    subst rs
    exact always_safe _ Temporal.prior_gate _ _ ok

-- A broken writer program and a search with no progress controls must fail closed.
example : safe (graph research []) (bad research) [.publish .prepare] = false := by decide +kernel
example : minima (graph research) choices (bad research) (success research) (runs []) [] = [] :=
  by decide +kernel

run_cmd
  Lean.Elab.Command.liftTermElabM do
    for name in [``mem_schedules, ``research_checked, ``prior_checked, ``research_support,
                 ``prior_support, ``discovered_safe] do
      Assurance.Language.auditAxioms name

def report (c : Claim) : Lean.Json :=
  let ids (p : Model → Bool) := work.zipIdx.filterMap fun (es, i) =>
    if safe (graph c []) p es then none else some i
  Lean.Json.mkObj [
    ("unsafe", Lean.toJson (ids (bad c))),
    ("unsupported", Lean.toJson (ids (unsupported c))),
    ("stale", Lean.toJson (ids (·.stale))),
    ("duplicate", Lean.toJson (ids (fun s => decide (1 < s.writes)))),
    ("solutions", Lean.toJson (solutions c)), ("supportOnly", Lean.toJson (supportOnly c)),
    ("witnesses", Lean.toJson (selected.map fun r => (r, witness c r)))]

#eval IO.println (Lean.Json.mkObj [("work", Lean.toJson work), ("research", report research),
  ("prior-use", report priorUse)]).compress

end ConcurrentReview
