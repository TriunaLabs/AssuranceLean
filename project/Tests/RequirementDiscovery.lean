import AssuranceLean.RequirementDiscovery
import Tests.RequirementEvolution

set_option warningAsError true
open Assurance Assurance.UniversalTransfer Assurance.RequirementDiscovery
open ClaimExamples UniversalReview ReviewContract RepairReview SemanticReview EvolvedReview

namespace InspectReview

abbrev Grant := Phase × Bool × Bool

/-- A grant admits an additional operation in one exact context. It does
not alter the requirements for any old call, including commit. -/
inductive Action where
  | old (i : Request)
  | inspect (g : Grant) (actor : Nat)

def matchesGrant (a : Claim) (v : View) (g : Grant) :=
  g.1 != .pending && decide ((v.phase, supported a v.data, v.receipt.isSome) = g)

def allowed (grants : List Grant) : Action → Bool
  | .old _ => true
  | .inspect g _ => grants.contains g

def specStep (a : Claim) (s : View) : Action → Bool × View
  | .old i => requirement a s i
  | .inspect g k =>
    if matchesGrant a s g then (true, {s with copies := put s k (some s.epoch)})
    else (false, s)

def sqlStep (a : Claim) (q : Query) (s : View) : Action → Bool × View
  | .old i => update a q s i
  | .inspect g k =>
    if matchesGrant a s g then (true, {s with copies := put s k (some s.epoch)})
    else (false, s)

def logStep (a : Claim) (p : Policy) (s : View) : Action → Bool × Entry
  | .old i => EvolvedReview.write a p s i
  | .inspect g k =>
    if matchesGrant a s g then (true, .regular (.read k (some s.epoch)))
    else (false, .regular .ignored)

def appendStep (a : Claim) (p : Policy) (d : Temporal.Snapshot) (log : List Entry) (i : Action) :=
  let r := logStep a p (fold d log) i
  let next := log ++ [r.2]
  ((r.1, fold d next), next)

def observe (f : View → Action → Bool × View) (s : View) (i : Action) := (f s i, (f s i).2)

def run (a : Claim) (d : Temporal.Snapshot) (src : Implementation) (xs : List Action) :=
  match src with
  | .sql q => trace (observe (sqlStep a q)) (initial d) xs
  | .log p => trace (appendStep a p d) [] xs

def satisfies (a : Claim) (src : Implementation) (grants : List Grant) : Prop :=
  ∀ d xs, xs.all (allowed grants) = true →
    run a d src xs = trace (observe (specStep a)) (initial d) xs

/-- Only the reopened phase needs a new proof case. A current inspection
copy may exist even while the underlying evidence is missing. -/
def guarded (q : Query) :=
  [false, true].all fun same => [false, true].all fun zero =>
    [false, true].all fun spent => !q.selects same zero .reopened spent

def Holds (a : Claim) (q : Query) (v : View) :=
  Stable a v ∨ (guarded q = true ∧ v.phase = .reopened ∧ Valid v)

variable {a : Claim} {v : View} {q : Query} {p : Policy} {grants : List Grant}

theorem valid (h : Holds a q v) : Valid v :=
  h.elim stableTickets (fun h => h.2.2)

theorem approved (h : Holds a q v) (e : v.phase = .approved) : v.receipt.isSome = true := by
  rcases h with (safe | spent) | other
  · exact (safe.approved e).1
  · exact spent.1
  · simp [other.2.1] at e

theorem old (ok : sufficientNow q = true) (h : Holds a q v) (i : Request) :
    update a q v i = requirement a v i ∧ Holds a q (requirement a v i).2 := by
  rcases h with before | ⟨guard, ph, hv⟩
  · exact ⟨conforms ok before i, Or.inl (preserved ok before i)⟩
  cases i with
  | reconsider n => simp [update, requirement, canReturn, ph, Holds, guard, hv]
  | ordinary op =>
    have imm : (q.assignment != .deferred) = true := by
      simp only [sufficientNow, sufficient, Bool.and_eq_true] at ok
      exact ok.1.1.2
    have blocked (n : Nat) : q.writes v.epoch n .reopened v.receipt.isSome = false := by
      simp only [guarded, List.all_eq_true, Bool.not_eq_true'] at guard
      have both (b : Bool) : b ∈ [false, true] := by cases b <;> decide
      simp [Query.writes, guard _ (both (v.epoch == n)) _ (both (v.epoch == 0)) _ (both v.receipt.isSome)]
    have same : relational a q v op = decideCall a v op := by
      cases op with
      | read k => simp [relational, decideCall, meaning]; rfl
      | commit k auth =>
        cases hc : v.copies k <;> cases auth <;>
          simp [relational, decideCall, hc, blocked, permitted, ph] <;> rfl
      | publish n d => cases hs : supported a d <;> simp [relational, decideCall, meaning, imm, hs]
      | notify => simp [relational, decideCall, meaning]
    refine ⟨same, Or.inr ⟨guard, ?_, ?_⟩⟩
    · change (decideCall a v op).2.phase = _
      cases op with
      | read | notify => simp [decideCall, ph]
      | publish n d => simp [decideCall, ph]; split <;> first | rfl | exact ph
      | commit k auth => cases hc : v.copies k <;> cases auth <;> simp [decideCall, hc, permitted, ph]
    · rw [requirement, ← same]
      exact invariant v hv a q op

def enough (q : Query) (grants : List Grant) : Prop :=
  ∀ b : Bool, (Phase.reopened, b, false) ∈ grants → guarded q = true

theorem step (ok : sufficientNow q = true) (allow : enough q grants)
    (h : Holds a q v) (i : Action) (legal : allowed grants i = true) :
    sqlStep a q v i = specStep a v i ∧ Holds a q (specStep a v i).2 := by
  cases i with
  | old i => exact old ok h i
  | inspect g k =>
    refine ⟨rfl, ?_⟩
    simp only [specStep]
    split
    · rename_i hit
      simp only [matchesGrant, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hit
      obtain ⟨nonpending, rfl⟩ := hit
      have hv : Valid {v with copies := put v k (some v.epoch)} := by
        intro j n
        simp only [put]
        split
        · simp; omega
        · exact valid h j n
      cases spent : v.receipt.isSome with
      | true => exact Or.inl (Or.inr ⟨spent, hv⟩)
      | false =>
        cases ph : v.phase with
        | pending => exact False.elim (nonpending ph)
        | approved => simp [approved h ph] at spent
        | reopened =>
          simp [allowed, ph, spent] at legal
          exact Or.inr ⟨allow _ legal, rfl, by simpa [ph] using hv⟩
    · exact h

/-- At an approved review a receipt necessarily exists. Enforce the bridge
on all reachable classes, including reopened reviews with current tickets. -/
def aligned (q : Query) (p : Policy) :=
  q.ceiling.isNone && (q.assignment != .deferred) == p.immediate &&
    [false,true].all fun same => [false,true].all fun zero =>
      [Phase.pending, .approved, .reopened].all fun ph => [false,true].all fun spent =>
        (ph == .approved && !spent) || q.selects same zero ph spent == accepts p same zero ph.temporal spent

theorem rowEvent (matchup : aligned q p = true) (h : Holds a q v) (op : Call) :
    relational a q v op = ((emit a a p v op).1, applyEvent v (emit a a p v op).2) := by
  simp only [aligned, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Bool.or_eq_true,
    Bool.not_eq_true'] at matchup
  have same (n : Nat) : q.writes v.epoch n v.phase v.receipt.isSome =
      allows p v.epoch (some n) v.phase.temporal v.receipt.isSome := by
    have both (b : Bool) : b ∈ [false, true] := by cases b <;> decide
    have phases : v.phase ∈ [Phase.pending, .approved, .reopened] := by cases v.phase <;> decide
    have eq := (matchup.2 _ (both (v.epoch == n)) _ (both (v.epoch == 0)) _ phases _
      (both v.receipt.isSome)).resolve_left (fun bad => by simp [approved h bad.1] at bad)
    unfold Query.writes
    rw [Option.isNone_iff_eq_none.mp matchup.1.1, eq]
    rfl
  cases op with
  | read k => simp [relational, emit, support, applyEvent]
  | commit k auth =>
    cases hc : v.copies k with
    | none => simp [relational, emit, hc, applyEvent]
    | some n =>
      cases auth
      · simp [relational, emit, hc, applyEvent]
      · simp only [relational, emit, hc, same, applyEvent]
        split <;> simp_all
  | publish n d =>
    simp only [relational, emit, support, matchup.1.2]
    split <;> rfl
  | notify =>
    cases hs : Temporal.supported a v.data <;> simp [relational, emit, support, applyEvent, hs]

theorem sqlProof (a : Claim) (ok : sufficientNow q = true) (allow : enough q grants) :
    satisfies a (.sql q) grants := by
  intro d xs legal
  have aux (s : View) (h : Holds a q s) :
      trace (observe (sqlStep a q)) s xs = trace (observe (specStep a)) s xs := by
    induction xs generalizing s with
    | nil => rfl
    | cons i xs ih =>
      simp only [List.all_cons, Bool.and_eq_true] at legal
      obtain ⟨eq, next⟩ := step ok allow h i legal.1
      simp only [trace, observe, eq, ih legal.2 _ next]
  exact aux _ (Or.inl (Or.inl (start a d)))

theorem logProof (a : Claim) (ok : sufficientNow q = true) (allow : enough q grants)
    (matchup : aligned q p = true) : satisfies a (.log p) grants := by
  intro d xs legal
  have aux (log : List Entry) (v : View) (h : Holds a q v) (proj : fold d log = v) :
      trace (appendStep a p d) log xs = trace (observe (specStep a)) v xs := by
    induction xs generalizing log v with
    | nil => rfl
    | cons i xs ih =>
      simp only [List.all_cons, Bool.and_eq_true] at legal
      obtain ⟨eq, next⟩ := step ok allow h i legal.1
      have same : specStep a v i = ((logStep a p v i).1, applyEntry v (logStep a p v i).2) := by
        rw [← eq]
        cases i with
        | old r =>
          cases r with
          | ordinary op => exact rowEvent matchup h op
          | reconsider n => simp only [sqlStep, update, logStep, EvolvedReview.write]; split <;> rfl
        | inspect g k => simp only [sqlStep, logStep]; split <;> rfl
      have advance : fold d (log ++ [(logStep a p v i).2]) = (specStep a v i).2 := by
        rw [same]
        change (log ++ _).foldl applyEntry (initial d) = _
        rw [List.foldl_append, show log.foldl applyEntry (initial d) = v from proj]
        rfl
      simp only [trace, appendStep, observe, proj, advance, ih legal.2 _ _ next advance]
      exact congrArg (· :: _) (Prod.ext (congrArg Prod.fst same).symm rfl)
  exact aux [] _ (Or.inl (Or.inl (start a d))) rfl

def clears (excluded : List Grant) (q : Query) :=
  sufficientNow q && (guarded q ||
    [false, true].all fun b => excluded.contains (.reopened, b, false))

def safeExcept (excluded : List Grant) : Implementation → Bool
  | .sql q => clears excluded q
  | .log p => clears excluded (bridge p) && aligned (bridge p) p

theorem universalExcept (a : Claim) (src : Implementation) {excluded : List Grant}
    (ok : safeExcept excluded src = true) (avoid : ∀ c ∈ excluded, c ∉ grants) :
    satisfies a src grants := by
  have aux {r : Query} (hr : clears excluded r = true) :
      sufficientNow r = true ∧ enough r grants := by
    simp only [clears, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
      List.contains_iff_mem] at hr
    refine ⟨hr.1, fun b hb => hr.2.resolve_right ?_⟩
    exact fun both => avoid _ (both b (by cases b <;> decide)) hb
  cases src with
  | sql q => exact sqlProof a (aux ok).1 (aux ok).2
  | log p =>
    simp only [safeExcept, Bool.and_eq_true] at ok
    exact logProof a (aux ok.1).1 (aux ok.1).2 ok.2

structure Failure where
  grant : Grant
  path : List Action
  expected : List Observation
  observed : List Observation

def exposes (a : Claim) (src : Implementation) (f : Failure) :=
  let d := opening a
  f.path.all (allowed [f.grant]) &&
    decide ((run a d src f.path).map summary = f.observed) &&
    decide ((trace (observe (specStep a)) (initial d) f.path).map summary = f.expected) &&
    decide (f.observed ≠ f.expected)

theorem refute (a : Claim) (src : Implementation) (f : Failure)
    (yes : exposes a src f = true) (admitted : f.grant ∈ grants) :
    ¬ satisfies a src grants := by
  simp only [exposes, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at yes
  intro ok
  have legal : f.path.all (allowed grants) = true := by
    apply List.all_eq_true.mpr
    intro i hi
    have h := yes.1.1.1 i hi
    cases i with
    | old => rfl
    | inspect g k =>
      simp [allowed] at h
      simp [allowed, h, admitted]
  apply yes.2
  rw [← yes.1.2, ← yes.1.1.2, ok _ _ legal]

/-- Unit cost is one atomic predicate or veto. The remaining SQL edits
and event additions are included even when they cannot fix this change. -/
inductive Change where
  | row (e : Edit)
  | veto (e : Veto)

def modifyOne : Implementation → Change → Implementation
  | .sql q, .row e => .sql (editQuery q e)
  | .log p, .veto v => .log {p with vetoes := p.vetoes ++ [v]}
  | src, _ => src

def modify (src : Implementation) (es : List Change) := es.foldl modifyOne src

structure Finding where
  id : Nat
  source : Implementation
  failures : List Failure
  patch : List Change
  target : Target

def Finding.broken (f : Finding) := f.failures.map Failure.grant

def check (a : Claim) (f : Finding) :=
  goodNow f.source && safeExcept f.broken f.source &&
    f.failures.all (exposes a f.source) &&
    decide (f.patch.length ≤ 1) && safeExcept [] (modify f.source f.patch) &&
    decide (render (modify f.source f.patch) = f.target)

def justified (a : Claim) (f : Finding) :=
  meets a f.source ∧ render (modify f.source f.patch) = f.target ∧
  Discovery (satisfies a) f.source f.broken modify f.patch ∧
  ∀ gs, let edits := choose f.broken gs f.patch
        satisfies a (modify f.source edits) gs ∧
        ∀ es, satisfies a (modify f.source es) gs → edits.length ≤ es.length

theorem sound (a : Claim) (f : Finding) (h : check a f = true) : justified a f := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨past, safe⟩, bad⟩, small⟩, fixed⟩, target⟩ := h
  have cert : Discovery (satisfies a) f.source f.broken modify f.patch := by
    refine ⟨fun _ avoid => universalExcept a _ safe avoid, ?_,
      fun _ => universalExcept a _ fixed (by simp), small⟩
    intro gs g member used
    obtain ⟨fail, hf, rfl⟩ := List.mem_map.mp member
    exact refute a _ fail (bad fail hf) used
  exact ⟨provesNow a _ past, target, cert, RequirementDiscovery.minimum cert rfl⟩

def covers (xs : List Finding) (targets : List Target) (ids : List Nat) :=
  targets.length == ids.length && (targets.zip ids).all fun (t, id) =>
    (xs.find? (fun f => f.id == id)).any fun f => decide (render f.source = t)

def coverage (xs : List Finding) (prior : List Assessment) (allIds chosen : List Nat) :=
  covers xs (prior.flatMap (·.repairs.targets)) allIds &&
  covers xs (prior.map (·.pick.target)) chosen &&
  decide (xs.map Finding.id).Nodup && xs.all fun f => allIds.contains f.id

theorem batch (a : Claim) (xs : List Finding) (prior : List Assessment) (allIds chosen : List Nat)
    (linked : coverage xs prior allIds chosen = true)
    (checked : xs.all (check a) = true) :
    coverage xs prior allIds chosen = true ∧ ∀ f ∈ xs, justified a f :=
  ⟨linked, fun f hf => sound a f (List.all_eq_true.mp checked f hf)⟩

end InspectReview
