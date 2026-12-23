import AssuranceLean.RequirementGeneration
import Tests.RequirementDiscovery

set_option warningAsError true
open Assurance Assurance.RequirementGeneration ClaimExamples UniversalReview
open ReviewContract EvolvedReview RepairReview InspectReview SemanticReview

namespace GuardReview

inductive Site where
  | intact | joinCurrent | whereCurrent | wherePending | whereUnapproved
  | whereUnspent | preserve | moved | spent | approved | reopened
  deriving DecidableEq, Lean.ToJson

inductive Backup where
  | revision | pending | receipt
  deriving DecidableEq, Lean.ToJson

def clause : Clause → Option Site
  | .current => some .whereCurrent
  | .pending => some .wherePending
  | .unapproved => some .whereUnapproved
  | .unspent => some .whereUnspent
  | .initial => none

def veto : Veto → Option Site
  | .moved => some .moved
  | .spent => some .spent
  | .approved => some .approved
  | .reopened => some .reopened
  | .later => none

def sites : Implementation → List Site
  | .sql q => (if q.joinCurrent then [.joinCurrent] else []) ++ q.filters.filterMap clause ++
      (if q.preserve then [.preserve] else [])
  | .log p => p.vetoes.filterMap veto

def withoutSite (s : Site) : Implementation → Implementation
  | .sql q => .sql {q with
      joinCurrent := q.joinCurrent && s != .joinCurrent
      filters := q.filters.filter (fun c => clause c != some s)
      preserve := q.preserve && s != .preserve}
  | .log p => .log {p with vetoes := p.vetoes.filter (fun v => veto v != some s)}

structure Input where
  same : Bool
  phase : Phase
  spent : Bool
  live : Bool

def base : Input := ⟨true, .pending, false, true⟩

/-- Contrast one field at a time, including the evidence input even when
the implementation delegates that check to ticket issuance. -/
def neighbors : List Input :=
  [{base with same := false}, {base with phase := .approved}, {base with phase := .reopened},
   {base with spent := true}, {base with live := false}]

def contract (a : Claim) (i : Input) : Bool :=
  let d := opening a
  let data := if i.live then d else {d with evidence := {d.evidence with right := none}}
  permitted a {initial data with
    epoch := 1, phase := i.phase
    receipt := if i.spent then some (0,0) else none} (if i.same then 1 else 0)

def test (s : Site) (i : Input) : Bool :=
  match s with
  | .joinCurrent | .whereCurrent | .moved => i.same
  | .wherePending => i.phase == .pending
  | .whereUnapproved | .approved => i.phase != .approved
  | .whereUnspent | .preserve | .spent => !i.spent
  | .reopened => i.phase != .reopened
  | .intact => true

def changes (a : Claim) (src : Implementation) :=
  generate (sites src) base neighbors (contract a) test

/-- Return to the actual SQL or event semantics for the decision. -/
def decision (src : Implementation) (same zero : Bool) (ph : Phase) (spent : Bool) :=
  match src with
  | .sql q => q.selects same zero ph spent
  | .log p => accepts p same zero ph.temporal spent

def gate (same : Bool) (ph : Phase) (spent : Bool) : Backup → Bool
  | .revision => same
  | .pending => ph == .pending
  | .receipt => !spent

def admits (src : Implementation) (es : List Backup) (v : View) (n : Nat) : Bool :=
  let same := n == v.epoch
  let spent := v.receipt.isSome
  decision src same (v.epoch == 0) v.phase spent && es.all (gate same v.phase spent)

def afterHistory (a : Claim) (d : Temporal.Snapshot) (xs : List Action) :=
  xs.foldl (fun v i => (specStep a v i).2) (initial d)

/-- The strengthened obligation applies at any commit with a held copy
and a matching credential after an arbitrary legal prefix. -/
def survives (a : Claim) (src : Implementation) (s : Site) (es : List Backup) :=
  ∀ d xs k n, let v := afterHistory a d xs
              v.copies k = some n → admits (withoutSite s src) es v n = permitted a v n

def reference : Query := ⟨true, [.pending], true, .direct, none⟩

theorem reachable (a : Claim) (d : Temporal.Snapshot) (xs : List Action) :
    Holds a reference (afterHistory a d xs) := by
  have aux (v : View) (h : Holds a reference v) :
      Holds a reference (xs.foldl (fun st i => (specStep a st i).2) v) := by
    induction xs generalizing v with
    | nil => exact h
    | cons i xs ih =>
      let gs : List Grant := match i with
        | .old _ => []
        | .inspect g _ => [g]
      have ok : allowed gs i = true := by cases i <;> simp [gs, allowed]
      exact ih _ (InspectReview.step (by decide +kernel : sufficientNow reference = true)
        (fun _ _ => by decide +kernel) h i ok).2
  exact aux _ (Or.inl (Or.inl (start a d)))

theorem normal {a : Claim} {v : View} {k n : Nat} (h : Holds a reference v)
    (ticket : v.copies k = some n) :
    permitted a v n = ((n == v.epoch) && v.phase == .pending && !v.receipt.isSome) := by
  rcases h with (safe | spent) | reopened
  · by_cases eq : n = v.epoch
    · have live := ((safe.tickets k n ticket).2 eq).2
      cases hr : v.receipt <;> simp [permitted, live, hr]
    · simp [permitted, eq]
  · cases hr : v.receipt <;> simp_all [permitted]
  · simp [permitted, reopened.2.1]

def sufficientGate (src : Implementation) (fix : Option Backup) :=
  [false,true].all fun same => [false,true].all fun zero =>
    [Phase.pending, .approved, .reopened].all fun ph => [false,true].all fun spent =>
      (ph == .approved && !spent) ||
      ((decision src same zero ph spent && fix.all (gate same ph spent)) ==
        (same && ph == .pending && !spent))

theorem sufficesFor {a : Claim} {src : Implementation} {s : Site} {fix : Option Backup}
    (ok : sufficientGate (withoutSite s src) fix = true) (es : List Backup)
    (includes : ∀ e, fix = some e → e ∈ es) : survives a src s es := by
  intro d xs k n v held
  have hv : Holds a reference v := reachable a d xs
  rw [normal hv held]
  simp only [sufficientGate, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', beq_iff_eq] at ok
  have both (b : Bool) : b ∈ [false,true] := by cases b <;> decide
  have phases : v.phase ∈ [Phase.pending,.approved,.reopened] := by cases v.phase <;> decide
  have e := (ok _ (both (n == v.epoch)) _ (both (v.epoch == 0)) _ phases _
    (both v.receipt.isSome)).resolve_left (fun bad => by simp [InspectReview.approved hv bad.1] at bad)
  apply Bool.eq_iff_iff.mpr
  simp only [admits, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Bool.not_eq_true']
  constructor
  · rintro ⟨accept, all⟩
    have f : fix.all (gate (n == v.epoch) v.phase v.receipt.isSome) = true := by
      cases h : fix with
      | none => rfl
      | some b => exact all b (includes b h)
    rw [accept, f] at e
    simpa using e.symm
  · rintro ⟨⟨current, pending⟩, absent⟩
    have keep := e.trans (show ((n == v.epoch) && v.phase == .pending && !v.receipt.isSome) = true
      by simp [current, pending, absent])
    simp only [Bool.and_eq_true] at keep
    refine ⟨keep.1, ?_⟩
    intro b _
    cases b <;> simp [gate, current, pending, absent]

/-- Connect the reduced vote to the matching credential branch of each
original interpreter. A capped query is outside the generated fragment. -/
def uncapped : Implementation → Bool
  | .sql r => r.ceiling.isNone
  | .log _ => true

def vote (a : Claim) (src : Implementation) (v : View) (k : Nat) :=
  match src with
  | .sql r => (relational a r v (.commit k true)).1
  | .log p => (emit a a p v (.commit k true)).1

theorem corresponds (a : Claim) (src : Implementation) (s : Site) (es : List Backup)
    (v : View) (k n : Nat) (held : v.copies k = some n) (ok : uncapped src = true) :
    admits (withoutSite s src) es v n =
      (vote a (withoutSite s src) v k && es.all (gate (n == v.epoch) v.phase v.receipt.isSome)) := by
  have rev : (n == v.epoch) = (v.epoch == n) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, eq_comm (a := n)]
  cases src with
  | sql r =>
    have cap : r.ceiling = none := Option.isNone_iff_eq_none.mp ok
    have yes (q : Query) : (relational a q v (.commit k true)).1 =
        q.writes v.epoch n v.phase v.receipt.isSome := by
      cases e : q.writes v.epoch n v.phase v.receipt.isSome <;> simp [relational, held, e]
    simp [admits, withoutSite, decision, vote, yes, Query.writes, cap, rev]
  | log p => simp [admits, withoutSite, decision, vote, emit, held, allows, rev]

structure Witness where
  path : List Action
  issued : Nat
  epoch : Nat
  phase : Phase
  spent : Bool

def isolated (a : Claim) (src : Implementation) (s : Site) (b : Backup) (w : Witness) :=
  let v := afterHistory a (opening a) w.path
  let matchesView := decide (v.copies 1 = some w.issued ∧ v.epoch = w.epoch ∧
    v.phase = w.phase ∧ v.receipt.isSome = w.spent)
  matchesView && !permitted a v w.issued && admits (withoutSite s src) [] v w.issued &&
    [Backup.revision, .pending, .receipt].all fun e =>
      gate (w.issued == v.epoch) v.phase v.receipt.isSome e == (e != b)

theorem forces {a : Claim} {src : Implementation} {s : Site} {b : Backup} {w : Witness}
    (h : isolated a src s b w = true) {es : List Backup} (ok : survives a src s es) : b ∈ es := by
  simp only [isolated, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true,
    beq_iff_eq] at h
  obtain ⟨⟨⟨⟨held, _⟩, denied⟩, accepted⟩, alone⟩ := h
  have yes := ok (opening a) w.path 1 w.issued held
  apply Classical.byContradiction
  intro missing
  have all : es.all (gate (w.issued == (afterHistory a (opening a) w.path).epoch)
      (afterHistory a (opening a) w.path).phase (afterHistory a (opening a) w.path).receipt.isSome) = true := by
    apply List.all_eq_true.mpr
    intro e he
    rw [alone e (by cases e <;> decide)]
    exact by simp; grind
  simp only [admits, List.all_nil, Bool.and_true] at accepted
  simp [admits, denied, accepted, all] at yes

structure Row where
  site : Site
  evidence : Option (Backup × Witness)

def repairFor (r : Row) := r.evidence.map Prod.fst

def checked (a : Claim) (src : Implementation) (r : Row) :=
  sufficientGate (withoutSite r.site src) (repairFor r) &&
    r.evidence.all fun pair => isolated a src r.site pair.1 pair.2

theorem exactRepair (a : Claim) (src : Implementation) (r : Row) (check : checked a src r = true)
    (es : List Backup) :
    survives a src r.site es ↔ ∀ b, repairFor r = some b → b ∈ es := by
  simp only [checked, Bool.and_eq_true] at check
  refine ⟨?_, sufficesFor check.1 es⟩
  intro ok b he
  obtain ⟨⟨b', w⟩, hw, rfl⟩ := Option.map_eq_some_iff.mp he
  have yes := check.2
  rw [hw] at yes
  exact forces (w := w) yes ok

structure Report where
  id : Nat
  src : Implementation
  results : List Row
  patch : List Backup

def verify (a : Claim) (r : Report) :=
  uncapped r.src &&
    decide (r.results.map Row.site = .intact :: changes a r.src) &&
    r.results.all (checked a r.src) &&
    decide (r.patch.Nodup ∧ ∀ e ∈ [Backup.revision, .pending, .receipt],
      e ∈ r.patch ↔ e ∈ needs repairFor r.results)

def correctReport (a : Claim) (r : Report) :=
  uncapped r.src = true ∧
  r.results.map Row.site = .intact :: changes a r.src ∧
  (∀ x ∈ r.results, ∀ es, survives a r.src x.site es ↔ ∀ b, repairFor x = some b → b ∈ es) ∧
  (∀ x ∈ r.results, survives a r.src x.site r.patch) ∧
  (∀ es, (∀ x ∈ r.results, survives a r.src x.site es) → r.patch.length ≤ es.length) ∧
  ∀ group : List Row, group ⊆ r.results →
    (∀ x ∈ group, survives a r.src x.site (needs repairFor group)) ∧
    ∀ es, (∀ x ∈ group, survives a r.src x.site es) → (needs repairFor group).length ≤ es.length

theorem sound (a : Claim) (r : Report) (h : verify a r = true) : correctReport a r := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨cap, labels⟩, ok⟩, distinct, same⟩ := h
  have exacts := fun x hx => exactRepair a r.src x (ok x hx)
  have equivalent (e : Backup) := same e (by cases e <;> decide)
  refine ⟨cap, labels, exacts, ?_, ?_, fun group sub =>
    RequirementGeneration.minimum (fun x => survives a r.src x.site) repairFor group
      (fun x hx => exacts x (sub hx))⟩
  · intro x hx
    apply (exacts x hx _).mpr
    intro b hb
    exact (equivalent b).mpr (member.mpr (List.mem_filterMap.mpr ⟨x, hx, hb⟩))
  · intro es good
    apply distinct.length_le_of_subset
    intro e he
    obtain ⟨x, hx, needed⟩ := List.mem_filterMap.mp (member.mp ((equivalent e).mp he))
    exact (exacts x hx es).mp (good x hx) e needed

def coverage (prior : List Finding) (ids : List Nat) (rs : List Report) :=
  prior.length == ids.length && decide (rs.map Report.id).Nodup &&
    (rs.all fun r => ids.contains r.id) &&
    (prior.zip ids).all fun (f, id) =>
      (rs.find? (fun r => r.id == id)).any fun r => decide (render r.src = f.target)

theorem batch (a : Claim) (prior : List Finding) (ids : List Nat) (rs : List Report)
    (linked : coverage prior ids rs = true) (h : rs.all (verify a) = true) :
    coverage prior ids rs = true ∧ ∀ r ∈ rs, correctReport a r :=
  ⟨linked, fun r hr => sound a r (List.all_eq_true.mp h r hr)⟩

end GuardReview
