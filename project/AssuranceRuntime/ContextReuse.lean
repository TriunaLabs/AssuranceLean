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

end AssuranceRuntime.ContextReuse
