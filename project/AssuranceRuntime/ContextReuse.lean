import AssuranceRuntime.ContextGuard
import AssuranceLean.EvidenceProfiles
set_option warningAsError true

namespace AssuranceRuntime.ContextReuse
open Lean ContextGuard Assurance

/-- Local, guarded reuse only. The host supplies authenticated pins and a monotone epoch. -/
structure Key where
  tenant : String
  purpose : String
  policy : String
  epoch : Nat
  runtime : String
  model : String
  tokenizer : String
  tokens : String
  manifest : String
  deriving FromJson, DecidableEq

def wellFormed (k : Key) : Bool :=
  [k.tenant, k.purpose, k.policy, k.runtime, k.model, k.tokenizer, k.tokens,
   k.manifest].all Completeness.isPin

structure Request where
  stored : Key
  live : Key
  handshake : Handshake
  profile : String
  scope : String
  exhibits : List (String × String)
  expires : Nat
  guarded : Bool
  reuseGrant : Bool
  deriving FromJson

def basis (ws : List Completeness.Witness) :=
  ws.map fun w => (w.kind, w.digest)

/-- Check at every use. A price estimate has no input to this predicate. -/
def eligible (r : Request) (profile scope : String) (ws : List Completeness.Witness) : Bool :=
  resume r.handshake && r.reuseGrant && r.guarded && wellFormed r.live &&
  decide (r.stored = r.live ∧ r.live.manifest = r.handshake.actual ∧
          r.handshake.now < r.expires ∧ r.profile = profile ∧ r.scope = scope ∧
          r.exhibits = basis ws)

theorem exact_reuse (r : Request) (p s : String) (ws : List Completeness.Witness) :
    eligible r p s ws = true ↔
    resume r.handshake = true ∧ r.reuseGrant = true ∧ r.guarded = true ∧
    wellFormed r.live = true ∧ r.stored = r.live ∧ r.live.manifest = r.handshake.actual ∧
    r.handshake.now < r.expires ∧ r.profile = p ∧ r.scope = s ∧ r.exhibits = basis ws := by
  simp [eligible, and_assoc]

theorem reject_drift (r : Request) (p s : String) (ws : List Completeness.Witness)
    (h : r.stored ≠ r.live ∨ r.exhibits ≠ basis ws) : eligible r p s ws = false := by
  rw [Bool.eq_false_iff]
  intro accepted
  have facts := (exact_reuse r p s ws).mp accepted
  grind

def study (r : Request) (s : Research.Submission) : Bool :=
  Research.ready s && eligible r "research" s.claim.citation s.claim.premises

def practice (r : Request) (d : Profiles.Dossier) : Bool :=
  Profiles.packet d && eligible r "prior-use" d.scope d.facts

theorem research_review (r : Request) (s : Research.Submission) (h : study r s = true) :
    Research.ready s = true := (Bool.and_eq_true _ _ |>.mp h).1

theorem practice_review (r : Request) (d : Profiles.Dossier) (h : practice r d = true) :
    Profiles.packet d = true := (Bool.and_eq_true _ _ |>.mp h).1

/-- The host authenticates the scoped journal. Lean evaluates each source at this tick. -/
structure Notice where
  ref : String
  kind : String
  start : Nat
  expiry : Nat
  deriving FromJson

structure Boundary where
  prior : String
  command : String
  request : Request
  links : List (String × String)
  events : List Notice
  deriving FromJson

def blocks (now : Nat) (ref : String) (n : Notice) : Bool :=
  n.ref == ref && decide (n.start ≤ now) &&
    (n.kind == "retire" || (n.kind == "challenge" && decide (now < n.expiry)))

def supportedAt (now : Nat) (ns : List Notice) (ref : String) : Bool :=
  Completeness.isPin ref &&
  ns.any (fun n => n.ref == ref && n.kind == "support" && decide (n.start ≤ now ∧ now < n.expiry)) &&
  !(ns.any (blocks now ref))

def current (b : Boundary) : Bool :=
  !b.links.isEmpty && decide (b.links.map Prod.fst = b.request.exhibits.map Prod.fst) &&
  b.events.all (fun n => ["support","challenge","retire"].contains n.kind) &&
  b.links.all (fun link => supportedAt b.request.handshake.now b.events link.2)

theorem blocked_source (b : Boundary) (link : String × String) (n : Notice)
    (l : link ∈ b.links) (e : n ∈ b.events)
    (h : blocks b.request.handshake.now link.2 n = true) : current b = false := by
  have veto : b.events.any (blocks b.request.handshake.now link.2) = true :=
    List.any_eq_true.mpr ⟨n, e, h⟩
  have bad : supportedAt b.request.handshake.now b.events link.2 = false := by
    simp [supportedAt, veto]
  have fail : (b.links.all fun k => supportedAt b.request.handshake.now b.events k.2) = false := by
    rw [Bool.eq_false_iff]
    intro ok
    have good := List.all_eq_true.mp ok link l
    simp [bad] at good
  simp [current, fail]

/-- One attempt per signed operation. A failed check consumes the attempt. -/
def advance (prior command : String) (ok : Bool) : String :=
  if !ok then "quarantined"
  else match prior, command with
    | "new", "build" => "built"
    | "built", "restore" => "restored"
    | "restored", "dispatch" => "running"
    | "running", "finish" => "accepted"
    | _, _ => "quarantined"

def decideStep (b : Boundary) (review : Bool) :=
  advance b.prior b.command (current b && review)

theorem stale_step (b : Boundary) (review : Bool) (h : current b = false) :
    decideStep b review = "quarantined" := by
  simp [decideStep, h, advance]

theorem before_dispatch (p c : String) (ok : Bool) :
    advance p c ok = "running" ↔ p = "restored" ∧ c = "dispatch" ∧ ok = true := by
  unfold advance
  split <;> simp_all
  split <;> simp_all <;> grind

theorem before_accept (p c : String) (ok : Bool) :
    advance p c ok = "accepted" ↔ p = "running" ∧ c = "finish" ∧ ok = true := by
  unfold advance
  split <;> simp_all
  split <;> simp_all <;> grind

def replay (p : String) (xs : List (String × Bool)) :=
  xs.foldl (fun state e => advance state e.1 e.2) p

theorem terminal (xs : List (String × Bool)) :
    replay "quarantined" xs = "quarantined" := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have stuck : advance "quarantined" x.1 x.2 = "quarantined" := by
      cases h : x.2 <;> simp [advance]
    unfold replay
    rw [List.foldl_cons, stuck]
    exact ih

theorem no_revival (p c : String) (xs : List (String × Bool)) :
    replay p ((c, false) :: xs) = "quarantined" := by
  exact terminal xs

end AssuranceRuntime.ContextReuse
