import AssuranceLean.SemanticTransfer
import Tests.KnowledgeTransfer

set_option warningAsError true

open Assurance Assurance.Knowledge ClaimExamples StructuralRepairs TransactionRepairs
open TransactionAlternatives StoreConformance KnowledgeTransfer

namespace SemanticReview

inductive Veto where
  | moved | later | spent | approved | reopened
  deriving DecidableEq

structure Policy where
  vetoes : List Veto
  immediate : Bool
  deriving DecidableEq

def accepts (p : Policy) (same zero : Bool) (phase : Temporal.Phase) (spent : Bool) : Bool :=
  !(p.vetoes.any fun
    | .moved => !same
    | .later => !zero
    | .spent => spent
    | .approved => phase == .approved
    | .reopened => phase == .reopened)

def allows (p : Policy) (epoch : Nat) (ticket : Option Nat) (phase : Temporal.Phase)
    (spent : Bool) : Bool :=
  ticket.any fun issued => accepts p (epoch == issued) (epoch == 0) phase spent

def publish (p : Policy) (phase : Temporal.Phase) (supported : Bool) :=
  if p.immediate && !supported then Temporal.Phase.reopened else phase

inductive Probe where
  | commit (epoch : Nat) (ticket : Option Nat) (phase : Temporal.Phase) (spent : Bool)
  | update (phase : Temporal.Phase) (supported : Bool)

def probes : List Probe :=
  let copies : List (Nat × Option Nat) :=
    [(0, none), (0, some 0), (1, some 0), (1, some 1), (2, some 1), (2, some 2)]
  let phases : List Temporal.Phase := [.pending, .approved, .reopened]
  (copies.flatMap fun (n, ticket) => phases.flatMap fun phase =>
    [Probe.commit n ticket phase false, .commit n ticket phase true]) ++
  phases.flatMap fun phase => [.update phase false, .update phase true]

def observe (p : Policy) : Probe → Bool
  | .commit n ticket phase spent => allows p n ticket phase spent
  | .update phase valid => publish p phase valid == .reopened

/-- Tie the target interpreter to receipt writes and publication outcomes
in the recovered history, including the suffix after a first divergence. -/
def realizes (c : Claim) (p : Policy) (e : Edge) : Bool :=
  let (x, op, y) := e
  match op with
  | .commit a =>
    let ticket := if a == .alice then x.alice else x.bob
    allows p x.revision ticket x.phase x.receipt.isSome == (x.receipt != y.receipt)
  | .publish _ =>
    let pair := fun r : Nat × Nat => EvidenceCandidates.Record.mk r.1 r.2
    let data : Temporal.Snapshot := ⟨⟨y.left.map pair, y.right.map pair⟩, y.tick⟩
    publish p x.phase (Temporal.supported c data) == y.phase
  | _ => true

structure Candidate where
  policy : Policy
  traces : List (Nat × List Edge)

structure Match where
  sql : SQL
  values : List Bool
  slot : Nat
  publication : Bool

def replayed (c : Claim) (p : Policy) (r : Replay) : Bool :=
  r.controlled.length == suite.length &&
    (suite.zip r.controlled).all (fun (ops, es) =>
      operations es == ops && es.all (realizes c p) && conforms c es && (firstFault c es).isNone) &&
    r.live.length == 8 && r.live.all fun (i, es) => decide (r.controlled[i]? = some es)

inductive Domain where
  | science | commercial

def Domain.claim : Domain → Claim
  | .science => research
  | .commercial => priorUse

def Domain.profile : Domain → String
  | .science => "research"
  | .commercial => "prior-use"

def corresponds (a b : Domain) (t : Trial) (m : Match) (d : Candidate) : Bool :=
  let src := entry a.profile t
  let check := fun finding ok =>
    SemanticTransfer.check src ⟨"synthetic", b.profile, "joined-review-v1", d.policy, finding⟩
      probes m.values observe ok
  m.sql == t.sql && m.publication == needsPublication t &&
    match t.rejection with
    | some r => d.traces.any fun (i, es) =>
      check (.counterexample i r.step)
        (counterexample b.claim ⟨i, r.step, es⟩ && sameTrace a.claim b.claim r.edges es &&
          es.all (realizes b.claim d.policy))
    | none => check (.bounded suite.length 8) d.traces.isEmpty

def validate (a b : Domain) (trials : List Trial) (links : List Match)
    (outputs : List Candidate) (fresh : List Replay) : Bool :=
  let ids := outputs.zipIdx.filterMap fun (p, i) => if p.traces.isEmpty then some i else none
  fresh.map Replay.target == ids &&
    fresh.all (fun r => outputs[r.target]?.any fun d => replayed b.claim d.policy r) &&
    trials.length == links.length && !trials.isEmpty &&
    (List.range outputs.length).all (links.map Match.slot).contains &&
    (trials.zip links).all fun (t, m) => outputs[m.slot]?.any (corresponds a b t m)

def guarded : Policy := ⟨[.moved, .spent], true⟩
def loose : Policy := ⟨[.spent], true⟩

example : probes.length = 42 := by decide +kernel
example : allows guarded 0 (some 0) .pending false = allows loose 0 (some 0) .pending false := by decide +kernel
example : SemanticTransfer.check demo ⟨"w", "prior-use", "joined", loose, demo.finding⟩
    probes (probes.map (observe guarded)) observe true = false := by decide +kernel
example : SemanticTransfer.check demo ⟨"w", "prior-use", "joined", guarded, demo.finding⟩
    probes (probes.map (observe guarded)) observe false = false := by decide +kernel

end SemanticReview
