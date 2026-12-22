import AssuranceLean.RequirementEvolution
import Tests.RepairSelection

set_option warningAsError true
open Assurance Assurance.UniversalTransfer Assurance.RequirementCorrectness
open ClaimExamples UniversalReview ReviewContract RepairReview SemanticReview

namespace EvolvedReview

inductive Request where
  | ordinary (op : Call)
  | reconsider (expectedRevision : Nat)

def reset (s : View) : View :=
  {s with phase := .pending, epoch := s.epoch + 1, copies := fun _ => none}

/-- Reconsideration is a new review of the same evidence, never a new
entitlement to issue a receipt. The old operations retain their contract. -/
def requirement (a : Claim) (s : View) : Request → Bool × View
  | .ordinary op => decideCall a s op
  | .reconsider n =>
    if n = s.epoch ∧ s.phase = .approved ∧ s.receipt.isSome = true ∧ supported a s.data = true
    then (true, reset s) else (false, s)

def canReturn (a : Claim) (s : View) (n : Nat) : Bool :=
  s.phase == .approved && s.receipt.isSome && s.epoch == n && Temporal.supported a s.data

def update (a : Claim) (q : Query) (s : View) : Request → Bool × View
  | .ordinary op => relational a q s op
  | .reconsider n =>
    if canReturn a s n then
      (true, {s with epoch := s.epoch + 1, phase := .pending, copies := fun _ => none})
    else (false, s)

def observe (f : View → Request → Bool × View) (s : View) (i : Request) :=
  (f s i, (f s i).2)

inductive Entry where
  | regular (e : UniversalReview.Event)
  | reconsidered

def applyEntry (s : View) : Entry → View
  | .regular e => applyEvent s e
  | .reconsidered => reset s

def write (a : Claim) (p : Policy) (s : View) : Request → Bool × Entry
  | .ordinary op =>
    let r := emit a a p s op
    (r.1, .regular r.2)
  | .reconsider n =>
    if canReturn a s n then (true, .reconsidered) else (false, .regular .ignored)

def fold (d : Temporal.Snapshot) (log : List Entry) := log.foldl applyEntry (initial d)

def events (a : Claim) (p : Policy) (d : Temporal.Snapshot) (log : List Entry) (i : Request) :=
  let r := write a p (fold d log) i
  let next := log ++ [r.2]
  ((r.1, fold d next), next)

def meets (a : Claim) : Implementation → Prop
  | .sql q => ∀ d, Meets (observe (requirement a)) (observe (update a q)) (initial d) (initial d)
  | .log p => ∀ d, Meets (observe (requirement a)) (events a p d) (initial d) []

/-- The original invariant applies until a receipt exists. After that,
even a newly issued current ticket cannot authorize another write. -/
def Stable (a : Claim) (s : View) := Safe a s ∨ (s.receipt.isSome = true ∧ Valid s)

def sufficientNow (q : Query) : Bool :=
  sufficient q && [false, true].all fun same => [false, true].all fun zero =>
    [Phase.pending, .approved, .reopened].all fun ph => !q.selects same zero ph true

variable {a : Claim} {s : View} {q : Query}

theorem stableTickets (h : Stable a s) : Valid s := by
  rcases h with before | after
  · exact fun i n e => (before.tickets i n e).1
  · exact after.2

theorem noWrite (ok : sufficientNow q = true) (spent : s.receipt.isSome = true) (n : Nat) :
    q.writes s.epoch n s.phase s.receipt.isSome = false := by
  simp only [sufficientNow, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at ok
  have both (b : Bool) : b ∈ [false, true] := by cases b <;> decide
  have phases : s.phase ∈ [Phase.pending, .approved, .reopened] := by cases s.phase <;> decide
  have blocked := ok.2 _ (both (s.epoch == n)) _ (both (s.epoch == 0)) _ phases
  simp [Query.writes, spent, blocked]

theorem ordinary (ok : sufficientNow q = true) (h : Stable a s) (op : Call) :
    relational a q s op = decideCall a s op := by
  have base : sufficient q = true := by
    simp only [sufficientNow, Bool.and_eq_true] at ok
    exact ok.1
  rcases h with before | ⟨spent, _⟩
  · exact congrArg Prod.fst (agreement base before op)
  have imm : (q.assignment != .deferred) = true := by
    simp only [sufficient, Bool.and_eq_true] at base
    exact base.1.2
  have denied (n : Nat) : permitted a s n = false := by
    cases hr : s.receipt <;> simp_all [permitted]
  cases op with
  | read k =>
    simp [relational, decideCall, meaning]
    rfl
  | commit k auth =>
    cases hc : s.copies k <;> cases auth <;>
      simp only [relational, decideCall, hc, noWrite ok spent, denied] <;> rfl
  | publish rev d => cases hs : supported a d <;> simp [relational, decideCall, meaning, imm, hs]
  | notify => simp [relational, decideCall, meaning]

theorem conforms (ok : sufficientNow q = true) (h : Stable a s) (i : Request) :
    update a q s i = requirement a s i := by
  cases i with
  | ordinary op => exact ordinary ok h op
  | reconsider n =>
    have ready : canReturn a s n = true ↔ n = s.epoch ∧ s.phase = .approved ∧
        s.receipt.isSome = true ∧ supported a s.data = true := by
      simp only [canReturn, Bool.and_eq_true, beq_iff_eq, meaning]
      grind
    simp only [update, requirement, reset, ready]

theorem retains (spent : s.receipt.isSome = true) (op : Call) :
    (decideCall a s op).2.receipt = s.receipt := by
  have denied (n : Nat) : permitted a s n = false := by
    cases hr : s.receipt <;> simp_all [permitted]
  cases op with
  | read | notify => rfl
  | publish rev d => simp only [decideCall]; split <;> rfl
  | commit k auth =>
    cases hc : s.copies k <;> cases auth <;> simp [decideCall, hc, denied]

theorem preserved (ok : sufficientNow q = true) (h : Stable a s) (i : Request) :
    Stable a (requirement a s i).2 := by
  cases i with
  | ordinary op =>
    have eq := ordinary ok h op
    rcases h with before | ⟨spent, valid⟩
    · exact Or.inl (maintained before op)
    · refine Or.inr ⟨?_, ?_⟩
      · simp only [requirement, retains spent, spent]
      · rw [requirement, ← eq]
        exact invariant s valid a q op
  | reconsider n =>
    simp only [requirement]
    split
    · rename_i yes
      exact Or.inr ⟨yes.2.2.1, by simp [Valid, reset]⟩
    · exact h

theorem sqlProof (a : Claim) (ok : sufficientNow q = true) : meets a (.sql q) := by
  intro d
  apply inductive_check _ _ (Stable a)
  · exact fun _ h i => preserved ok h i
  · intro v h i
    simp only [observe, conforms ok h]
  · exact Or.inl (start a d)

theorem logProof (a : Claim) {p : Policy} (ok : sufficientNow q = true)
    (same : certified q p = true) : meets a (.log p) := by
  intro d
  apply of_simulation _ _ (fun log v => Stable a v ∧ fold d log = v)
  · intro log v h i
    have step : requirement a v i = ((write a p v i).1, applyEntry v (write a p v i).2) := by
      rw [← conforms ok h.1]
      cases i with
      | ordinary op => exact one a a same v (stableTickets h.1) op
      | reconsider n => simp only [update, write]; split <;> rfl
    have next : fold d (log ++ [(write a p v i).2]) = (requirement a v i).2 := by
      rw [step]
      change (log ++ _).foldl applyEntry (initial d) = _
      rw [List.foldl_append, show log.foldl applyEntry (initial d) = v from h.2]
      rfl
    simp only [events, h.2, next, observe]
    have reply := congrArg Prod.fst step
    exact ⟨Prod.ext reply.symm rfl, preserved ok h.1 i, trivial⟩
  · exact ⟨Or.inl (start a d), rfl⟩

def goodNow : Implementation → Bool
  | .sql q => sufficientNow q
  | .log p => sufficientNow (bridge p) && certified (bridge p) p

theorem provesNow (a : Claim) (src : Implementation) (ok : goodNow src = true) : meets a src := by
  cases src with
  | sql q => exact sqlProof a ok
  | log p =>
    simp only [goodNow, Bool.and_eq_true] at ok
    exact logProof a ok.1 ok.2

structure Difference where
  path : List Request
  required : List Observation
  observed : List Observation

def replay (a : Claim) (src : Implementation) (xs : List Request) :=
  let d := opening a
  match src with
  | .sql q => trace (observe (update a q)) (initial d) xs
  | .log p => trace (events a p d) [] xs

def exposes (a : Claim) (w : Option Difference) (src : Implementation) : Bool :=
  match w with
  | none => false
  | some failure =>
    decide ((replay a src failure.path).map summary = failure.observed) &&
    decide ((trace (observe (requirement a)) (initial (opening a)) failure.path).map summary =
      failure.required) && decide (failure.observed ≠ failure.required)

theorem disprovesNow (a : Claim) (w : Option Difference) (src : Implementation)
    (h : exposes a w src = true) : ¬ meets a src := by
  cases w with
  | none => contradiction
  | some failure =>
    simp only [exposes, Bool.and_eq_true, decide_eq_true_eq] at h
    intro ok
    apply h.2
    rw [← h.1.1, ← h.1.2]
    cases src with
    | sql q => exact congrArg (List.map summary) (ok (opening a) failure.path)
    | log p => exact congrArg (List.map summary) (ok (opening a) failure.path)

structure Assessment where
  id : Nat
  source : Implementation
  previousPick : Bool
  witness : Option Difference
  repairs : Result
  pick : ReviewSelection.Choice

def checked (a : Claim) (v : Assessment) : Bool :=
  let src := v.source
  let p := v.repairs.plan
  good src && decide ([] ∈ space src) &&
    (v.witness.isSome == (p.cost != 0)) &&
    UniversalRepair.check (space src) (goodNow ∘ repair src)
      (exposes a v.witness ∘ repair src) p &&
    decide (v.repairs.targets = p.winners.map (render ∘ repair src)) &&
    ReviewSelection.checked src v.repairs v.pick

def justified (a : Claim) (v : Assessment) : Prop :=
  let src := v.source
  RequirementEvolution.Revalidated (correct a src) (space src) (meets a ∘ repair src)
    v.repairs.plan (ReviewSelection.penalty src) v.pick.edits ∧
  (meets a src ↔ v.repairs.plan.cost = 0) ∧
  (v.repairs.plan.cost ≠ 0 → exposes a v.witness src = true) ∧
  v.repairs.targets = v.repairs.plan.winners.map (render ∘ repair src) ∧
  v.pick.target = render (repair src v.pick.edits)

theorem sound (a : Claim) (v : Assessment) (h : checked a v = true) : justified a v := by
  simp only [checked, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨prior, empty⟩, _⟩, repairs⟩, targets⟩, pick⟩ := h
  simp only [ReviewSelection.checked, Bool.and_eq_true, decide_eq_true_eq] at pick
  have least : UniversalRepair.Minimum (space v.source) (meets a ∘ repair v.source) v.repairs.plan :=
    UniversalRepair.minimum (fun es => provesNow a (repair v.source es))
      (fun es => disprovesNow a v.witness (repair v.source es)) repairs
  have rechecked := RequirementEvolution.revalidate (proves a v.source prior) empty least pick.1.1
  have nil : repair v.source [] = v.source := by cases v.source <;> rfl
  refine ⟨rechecked, ?_, ?_, targets, pick.1.2⟩
  · simpa only [Function.comp_apply, nil] using rechecked.unchanged
  · intro nonzero
    simp only [UniversalRepair.check, Bool.and_eq_true, List.all_eq_true] at repairs
    have failed := repairs.2 [] empty
    simpa [nil, Ne.symm nonzero] using failed

/-- Bind every historical winner and prior selection to the exact program,
allowing multiple sources to reference the same target ID. -/
def covers (vs : List Assessment) (targets : List Target) (ids : List Nat) : Bool :=
  targets.length == ids.length && (targets.zip ids).all fun (t, id) =>
    (vs.find? (fun v => v.id == id)).any fun v => decide (render v.source = t)

def coverage (vs : List Assessment) (targets picks : List Target) (ids chosen : List Nat) :=
  covers vs targets ids && covers vs picks chosen &&
    decide (vs.map Assessment.id).Nodup &&
    vs.all fun v => ids.contains v.id && v.previousPick == chosen.contains v.id

theorem batch (a : Claim) (vs : List Assessment) (targets picks : List Target) (ids chosen : List Nat)
    (bound : coverage vs targets picks ids chosen = true)
    (h : vs.all (checked a) = true) :
    coverage vs targets picks ids chosen = true ∧ ∀ v ∈ vs, justified a v :=
  ⟨bound, fun v hv => sound a v (List.all_eq_true.mp h v hv)⟩

end EvolvedReview
