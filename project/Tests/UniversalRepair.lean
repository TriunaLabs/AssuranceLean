import AssuranceLean.UniversalRepair
import Tests.RequirementCorrectness

set_option warningAsError true
open Assurance Assurance.UniversalRepair Assurance.UniversalTransfer
open ClaimExamples UniversalReview ReviewContract SemanticReview

namespace RepairReview

inductive Implementation where
  | sql (q : Query)
  | log (p : Policy)

inductive Edit where
  | guardJoin | guardFilter | preserve | requireUnspent | pending | unapproved
  | atomic | dropInitial | replaceInitial | dropCeiling
  | moved | spent | approved | dropLater | replaceLater
  deriving DecidableEq

def has (q : Query) (c : Clause) := q.filters.any fun f => f.sql == c.sql

/-- One edit changes a predicate, a conflict action, a publication
assignment or a veto. Offer only changes to the original program. -/
def menu : Implementation → List Edit
  | .sql q =>
    [(!q.joinCurrent, Edit.guardJoin), (!has q .current, .guardFilter),
     (!q.preserve, .preserve), (!has q .unspent, .requireUnspent),
     (!has q .pending, .pending), (!has q .unapproved, .unapproved),
     (q.assignment == .deferred, .atomic), (has q .initial, .dropInitial),
     (has q .initial && !q.joinCurrent && !has q .current, .replaceInitial),
     (q.ceiling.isSome, .dropCeiling)].filterMap
      fun (ok, e) => if ok then some e else none
  | .log p =>
    [(!p.vetoes.contains .moved, Edit.moved), (!p.vetoes.contains .spent, .spent),
     (!p.vetoes.contains .approved, .approved), (!p.immediate, .atomic),
     (p.vetoes.contains .later, .dropLater),
     (p.vetoes.contains .later && !p.vetoes.contains .moved, .replaceLater)].filterMap
      fun (ok, e) => if ok then some e else none

def space (src : Implementation) : List (List Edit) :=
  (subsets (menu src)).filter fun es =>
    !(es.contains .dropInitial && es.contains .replaceInitial) &&
    !(es.contains .dropLater && es.contains .replaceLater)

def editQuery (q : Query) : Edit → Query
  | .guardJoin => {q with joinCurrent := true}
  | .guardFilter => {q with filters := q.filters ++ [.current]}
  | .preserve => {q with preserve := true}
  | .requireUnspent => {q with filters := q.filters ++ [.unspent]}
  | .pending => {q with filters := q.filters ++ [.pending]}
  | .unapproved => {q with filters := q.filters ++ [.unapproved]}
  | .atomic => {q with assignment := .numbered}
  | .dropInitial => {q with filters := q.filters.filter fun f => f.sql != Clause.initial.sql}
  | .replaceInitial => {q with filters := q.filters.map fun
      | .initial => .current
      | f => f}
  | .dropCeiling => {q with ceiling := none}
  | _ => q

def editPolicy (p : Policy) : Edit → Policy
  | .moved => {p with vetoes := p.vetoes ++ [.moved]}
  | .spent => {p with vetoes := p.vetoes ++ [.spent]}
  | .approved => {p with vetoes := p.vetoes ++ [.approved]}
  | .atomic => {p with immediate := true}
  | .dropLater => {p with vetoes := p.vetoes.filter (· != .later)}
  | .replaceLater => {p with vetoes := p.vetoes.map fun
      | .later => .moved
      | v => v}
  | _ => p

def repair (src : Implementation) (es : List Edit) : Implementation :=
  match src with
  | .sql q => .sql (es.foldl editQuery q)
  | .log p => .log (es.foldl editPolicy p)

/-- The bridge is only a proposal. The event semantics must independently
agree with the proposed row semantics over every history. -/
def bridge (p : Policy) : Query :=
  let phase : List Clause :=
    if p.vetoes.contains .reopened then [.pending]
    else if p.vetoes.contains .approved then [.unapproved] else []
  ⟨p.vetoes.contains .moved, phase ++ (if p.vetoes.contains .later then [.initial] else []),
   p.vetoes.contains .spent, if p.immediate then .direct else .deferred, none⟩

def correct (a : Claim) : Implementation → Prop
  | .sql q => RowsOK a q
  | .log p => StreamOK a a p

def good : Implementation → Bool
  | .sql q => sufficient q
  | .log p => sufficient (bridge p) && certified (bridge p) p

theorem proves (a : Claim) (src : Implementation) (h : good src = true) : correct a src := by
  cases src with
  | sql q => exact verified a h
  | log p =>
    simp only [good, Bool.and_eq_true] at h
    exact (paired (universal a a h.2)).mp (verified a h.1)

/-- These histories can only refute. A silent search never proves a repair. -/
def probes : List (List Operation) :=
  [[.withdraw], [.read 0, .republish, .commit 0], [.republish, .read 0, .commit 0],
   [.read 0, .read 1, .commit 0, .commit 1], [.read 0, .withdraw, .commit 0],
   [.republish, .republish, .republish, .read 0, .commit 0]]

def actual (a : Claim) (src : Implementation) (xs : List Call) :=
  let d := opening a
  match src with
  | .sql q => trace (rows a q) (initial d) xs
  | .log p => trace (stream a a p d) [] xs

def bad (a : Claim) (src : Implementation) : Bool :=
  probes.any fun ops =>
    let xs := script 0 (opening a) ops
    decide ((actual a src xs).map summary ≠
      (trace (spec a) (initial (opening a)) xs).map summary)

theorem disproves (a : Claim) (src : Implementation) (h : bad a src = true) : ¬ correct a src := by
  obtain ⟨ops, _, fail⟩ := List.any_eq_true.mp h
  simp only [decide_eq_true_eq] at fail
  intro ok
  cases src with
  | sql q => exact fail (congrArg (List.map summary) (ok (opening a) (script 0 (opening a) ops)))
  | log p => exact fail (congrArg (List.map summary) (ok (opening a) (script 0 (opening a) ops)))

abbrev Target := Sum KnowledgeTransfer.SQL Policy

def render : Implementation → Target
  | .sql q => .inl q.sql
  | .log p => .inr p

structure Result where
  plan : Plan Edit
  targets : List Target

def checked (a : Claim) (src : Implementation) (r : Result) : Bool :=
  UniversalRepair.check (space src) (good ∘ repair src) (bad a ∘ repair src) r.plan &&
    decide (r.targets = r.plan.winners.map (render ∘ repair src))

def optimal (a : Claim) (src : Implementation) (r : Result) : Prop :=
  Minimum (space src) (correct a ∘ repair src) r.plan ∧
    r.targets = r.plan.winners.map (render ∘ repair src)

theorem batch (a : Claim) (sources : List Implementation) (results : List Result)
    (all : (sources.zip results).all (fun x => checked a x.1 x.2) = true)
    (size : sources.length = results.length) :
    sources.length = results.length ∧ ∀ x ∈ sources.zip results, optimal a x.1 x.2 := by
  refine ⟨size, ?_⟩
  rintro ⟨src, r⟩ hx
  have ok : checked a src r = true := List.all_eq_true.mp all _ hx
  simp only [checked, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ⟨minimum (fun es => proves a (repair src es)) (fun es => disproves a (repair src es)) ok.1, ok.2⟩

namespace Regression

-- A freshness veto alone allows Bob to replace Alice's receipt.
-- Both one-edit fixes must appear. Check the delivered programs too.
def broken : Implementation := .log { vetoes := [.moved], immediate := true }

def make (k : Nat) (xs : List (List Edit)) : Result :=
  {plan := {cost := k, winners := xs}, targets := xs.map (fun e => render (repair broken e))}

example : checked research broken (make 1 [[.approved], [.spent]]) = true := by decide +kernel
example : checked research broken (make 1 [[.approved]]) = false := by decide +kernel
example : checked priorUse broken (make 0 [[]]) = false := by decide +kernel
example : checked priorUse broken (make 2 [[.spent,.approved]]) = false := by decide +kernel
example : checked research broken {make 1 [[.approved], [.spent]] with targets := []} = false := by decide +kernel

-- The lower-cost candidate has neither a certificate nor a refutation.
example : UniversalRepair.check [[],[0]] (fun xs => !xs.isEmpty) (fun _ => false)
    {cost := 1, winners := [[0]]} = false := by decide +kernel

end Regression
end RepairReview
