import AssuranceLean.StateGraph
import Tests.EvidenceAdequacy

set_option warningAsError true
set_option maxHeartbeats 4000000
open Assurance Assurance.EvidenceCandidates Assurance.Revalidation.MinimumEvidence ClaimExamples

namespace Temporal

inductive Phase where
  | waiting | pending | approved | reopened
  deriving DecidableEq, Lean.ToJson, Repr

inductive Event where
  | first | second | prepare | approve | correctFirst | correctSecond | reassign | withdraw | deadline
  | republish
  deriving DecidableEq, Lean.ToJson, Repr

structure Snapshot where
  evidence : Evidence
  time : Nat
  deriving Lean.ToJson

structure State where
  phase : Phase
  snapshot : Snapshot
  deriving Lean.ToJson

def phases := [Phase.waiting, .pending, .approved, .reopened]
def events := [Event.first, .second, .prepare, .approve, .correctFirst, .correctSecond,
               .reassign, .withdraw, .deadline]

/-- The operational precondition uses the generated checks. The independent
reference below reads the joined records directly. Both use [16,20). -/
def eligible (c : Claim) (d : Snapshot) : Bool :=
  16 ≤ d.time && d.time < 20 && !(pool c).isEmpty &&
    (pool c).all (Atom.holds [d.evidence.left, d.evidence.right])

def supported (c : Claim) (d : Snapshot) : Bool :=
  decide (16 ≤ d.time ∧ d.time < 20) && joined d.evidence == some c.expected

def unsupported (c : Claim) (s : State) := decide (s.phase = .approved) && !supported c s.snapshot

/-- Apply a single legal change to the evidence. A correction replaces a value
on the same event. Reassignment changes only the second record's identifier. -/
def change (c : Claim) (d : Snapshot) (event : Event) : Option Snapshot := do
  guard (d.time < 20)
  let e := d.evidence
  match event with
  | .first =>
    guard e.left.isNone
    return ⟨⟨some ⟨1, c.expected.1⟩, e.right⟩, d.time⟩
  | .second =>
    guard e.right.isNone
    return ⟨⟨e.left, some ⟨1, c.expected.2⟩⟩, d.time⟩
  | .correctFirst =>
    let r ← e.left
    guard (r.value ≠ c.other.1)
    return ⟨⟨some {r with value := c.other.1}, e.right⟩, d.time⟩
  | .correctSecond =>
    let r ← e.right
    guard (r.value ≠ c.other.2)
    return ⟨⟨e.left, some {r with value := c.other.2}⟩, d.time⟩
  | .reassign =>
    let r ← e.right
    guard (r.key = 1)
    return ⟨⟨e.left, some {r with key := 2}⟩, d.time⟩
  | .withdraw =>
    guard e.right.isSome
    return ⟨⟨e.left, none⟩, d.time⟩
  | .deadline => return {d with time := 20}
  -- The concurrent publisher advances its revision even if the values did not change.
  | .republish => return d
  | _ => failure

def watch (c : Claim) (monitored : List Phase) (p : Phase) (d : Snapshot) : State :=
  if monitored.contains p && !eligible c d then ⟨.reopened, d⟩ else ⟨p, d⟩

/-- The hypothetical baseline validates the snapshot at preparation. Approval
consumes a pending ticket. Only watched phases react to later evidence loss. -/
def step (c : Claim) (monitored : List Phase) (s : State) (e : Event) : Option State :=
  if e = .prepare then
    if (s.phase = .waiting ∨ s.phase = .reopened) ∧ eligible c s.snapshot = true then
      some {s with phase := .pending}
    else none
  else if e = .approve then
    if s.phase = .pending then some {s with phase := .approved} else none
  else (change c s.snapshot e).map (watch c monitored s.phase)

def graph (c : Claim) (monitored : List Phase) : StateGraph State Event :=
  ⟨⟨.waiting, ⟨⟨none, none⟩, 16⟩⟩, events, step c monitored⟩

def hits (c : Claim) := (graph c []).shortest (unsupported c) 5

def good (c : Claim) (s : State) := decide (s.phase = .approved) && supported c s.snapshot

/-- Search all phase subsets. Require successful approval on every shortest
clean path as well as protection against every discovered failing history. -/
def clean (c : Claim) := (graph c []).shortest (good c) 5

def repairs (c : Claim) :=
  (graph c []).minimalRepairs (graph c) phases (good c) (unsupported c) 5

/-- Both implementations must check current evidence at preparation and
require a pending ticket for approval. The contract leaves later loss open. -/
def rules (c : Claim) : RequirementSet (List Phase) State where
  id := "snapshot-review"
  revision := "1"
  members := [
    ⟨"prepare", "1", "Check the current evidence.", fun ps s =>
      (step c ps s .prepare).isSome = true → eligible c s.snapshot = true⟩,
    ⟨"approve", "1", "Require a pending ticket.", fun ps s =>
      (step c ps s .approve).isSome = true → s.phase = .pending⟩]
  nonempty := by simp
  uniqueIds := by change (["prepare", "approve"] : List String).Nodup; decide

def candidate (c : Claim) (ps : List Phase) : AdequacyStudy.Candidate (rules c) :=
  ⟨ps, by
    intro s r h
    simp [rules] at h
    rcases h with rfl | rfl <;> simp [step] <;> grind⟩

def study (c : Claim) : AdequacyStudy (rules c) (List Event) Bool :=
  ⟨fun es => ((graph c []).replay es).isSome = true,
   fun ps es => ((graph c ps).replay es).any fun s => decide (s.phase = .approved)⟩

def trial (c : Claim) : (study c).Trial where
  reference := candidate c []
  alternatives := (repairs c).map (candidate c)
  probes := (clean c ++ hits c).filterMap fun es =>
    if h : ((graph c []).replay es).isSome = true then some ⟨es, h⟩ else none

def Protected (c : Claim) (s : State) : Prop :=
  s.phase = .pending ∨ s.phase = .approved → eligible c s.snapshot = true

theorem watched (c : Claim) (p : Phase) (d : Snapshot) :
    Protected c (watch c [.pending, .approved] p d) := by
  cases p <;> cases h : eligible c d <;> simp [Protected, watch, h]

theorem preserve (c : Claim) (s : State) (e : Event) (t : State) (safe : Protected c s)
    (ok : step c [.pending, .approved] s e = some t) : Protected c t := by
  unfold step at ok
  split at ok
  · split at ok
    · rename_i h
      cases ok
      exact fun _ => h.2
    · contradiction
  · split at ok
    · split at ok
      · rename_i h
        cases ok
        exact fun _ => safe (.inl h)
      · contradiction
    · obtain ⟨d, _, rfl⟩ := Option.map_eq_some_iff.mp ok
      exact watched c _ d

theorem safe_history (c : Claim) (exactGate : ∀ d, eligible c d = supported c d)
    (es : List Event) (t : State) (ok : (graph c [.pending, .approved]).replay es = some t)
    (approved : t.phase = .approved) : supported c t.snapshot = true := by
  have inv := (graph c [.pending, .approved]).invariant (Protected c)
    (by simp [Protected, graph]) (preserve c) es t ok
  rw [← exactGate]
  exact inv (.inr approved)

theorem research_gate (d : Snapshot) : eligible research d = supported research d := by
  have h : pool research = [.present 0, .valueIs 0 1, .present 1, .valueIs 1 12, .sameEvent 0 1] :=
    by decide +kernel
  rcases d with ⟨⟨_ | a, _ | b⟩, n⟩ <;>
    simp [eligible, supported, h, Atom.holds, List.getD, joined, Option.any,
      show research.expected = (1,12) from rfl] <;> grind

theorem prior_gate (d : Snapshot) : eligible priorUse d = supported priorUse d := by
  have h : pool priorUse = [.present 0, .valueIs 0 8, .present 1, .valueIs 1 42, .sameEvent 0 1] :=
    by decide +kernel
  rcases d with ⟨⟨_ | a, _ | b⟩, n⟩ <;>
    simp [eligible, supported, h, Atom.holds, List.getD, joined, Option.any,
      show priorUse.expected = (8,42) from rfl] <;> grind

def verify (c : Claim) : Bool :=
  let paths := hits c
  let weak := graph c []
  paths.length == 20 && paths == weak.failures (unsupported c) 5 &&
    (List.range 5).all (fun n => (weak.failures (unsupported c) n).isEmpty) &&
    paths.all (fun es => (weak.replay es).any (unsupported c)) &&
    (clean c).length == 2

theorem research_checked : verify research = true := by decide +kernel
theorem prior_checked : verify priorUse = true := by decide +kernel
theorem research_minimum : repairs research = [[.pending, .approved]] := by decide +kernel
theorem prior_minimum : repairs priorUse = [[.pending, .approved]] := by decide +kernel

theorem research_gap : (study research).Gap := (trial research).gap_of_found (by decide +kernel)
theorem prior_gap : (study priorUse).Gap := (trial priorUse).gap_of_found (by decide +kernel)

theorem discovered_safe (c : Claim) (profile : c = research ∨ c = priorUse)
    (ps : List Phase) (selected : ps ∈ repairs c) (es : List Event) (t : State)
    (ok : (graph c ps).replay es = some t) (approved : t.phase = .approved) :
    supported c t.snapshot = true := by
  rcases profile with rfl | rfl
  · rw [research_minimum, List.mem_singleton] at selected
    subst ps
    exact safe_history _ research_gate _ _ ok approved
  · rw [prior_minimum, List.mem_singleton] at selected
    subst ps
    exact safe_history _ prior_gate _ _ ok approved

-- Restoration alone must not restore approval. A fresh review can succeed.
def controls (c : Claim) : Bool :=
  let g := graph c [.pending, .approved]
  let restored := [Event.first, .second, .prepare, .approve, .withdraw, .second]
  (g.replay [.approve]).isNone && (g.replay [.first, .prepare]).isNone &&
    (g.replay [.first, .second, .prepare, .withdraw, .second, .approve]).isNone &&
    (g.replay restored).any (fun s => decide (s.phase = .reopened)) &&
    (g.replay (restored ++ [.prepare, .approve])).any (good c)

theorem recovery : controls research && controls priorUse := by decide +kernel

run_cmd
  Lean.Elab.Command.liftTermElabM do
    for name in [``StateGraph.mem_failures, ``research_checked, ``prior_checked, ``research_gap,
        ``prior_gap, ``discovered_safe, ``recovery] do
      Assurance.Language.auditAxioms name

def report (c : Claim) : Lean.Json :=
  let ps := repairs c
  let weak := graph c []
  let paths := (hits c).map fun es => Lean.Json.mkObj [
    ("events", Lean.toJson es), ("baseline", Lean.toJson (weak.trace es)),
    ("repaired", Lean.toJson (ps.map fun chosen => (graph c chosen).trace es))]
  Lean.Json.mkObj [("sources", Lean.toJson c.schema), ("claim", Lean.toJson c.terms),
    ("repairs", Lean.toJson ps), ("positive", Lean.toJson (clean c)),
    ("validByDepth", Lean.toJson ((List.range 6).map fun n => (weak.layer weak.initial n).length)),
    ("counterexamples", Lean.toJson paths)]

#eval IO.println (Lean.Json.mkObj [("research", report research), ("prior-use", report priorUse)]).compress

end Temporal
