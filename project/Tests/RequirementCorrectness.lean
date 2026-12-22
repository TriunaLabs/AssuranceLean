import AssuranceLean.RequirementCorrectness
import Tests.UniversalTransfer

set_option warningAsError true
open Assurance Assurance.UniversalTransfer Assurance.RequirementCorrectness
open UniversalReview ClaimExamples

namespace ReviewContract

/-- Required evidence is a complete same-key pair, in the contractual window.
Use raw records, independent of the implementation's eligibility function. -/
def supported (a : Claim) (d : Temporal.Snapshot) : Bool :=
  match d.evidence.left, d.evidence.right with
  | some x, some y => decide (16 ≤ d.time ∧ d.time < 20 ∧ x.key = y.key ∧
      x.value = a.expected.1 ∧ y.value = a.expected.2)
  | _, _ => false

theorem meaning (a : Claim) (d : Temporal.Snapshot) :
    Temporal.supported a d = supported a d := by
  rcases d with ⟨⟨l,r⟩, t⟩
  cases l <;> cases r <;> simp [Temporal.supported, joined, supported]
  apply Bool.eq_iff_iff.mpr
  simp [Prod.ext_iff, and_assoc]

def permitted (a : Claim) (s : View) (issued : Nat) : Bool :=
  issued == s.epoch && s.phase == .pending && s.receipt.isNone && supported a s.data

/-- A fresh supported first commit is mandatory. Tokens matching a held copy
are consumed even on refusal. Bad credentials leave the copy alone. -/
def decideCall (a : Claim) (s : View) : Call → Bool × View
  | .read i =>
    let ok := s.phase == .pending && supported a s.data
    (ok, {s with copies := fun j => if j = i then (if ok then some s.epoch else none) else s.copies j})
  | .commit i valid =>
    match s.copies i, valid with
    | some n, true =>
      let cleared := {s with copies := fun j => if j = i then none else s.copies j}
      if permitted a s n then (true, {cleared with receipt := some (i, s.epoch), phase := .approved})
      else (false, cleared)
    | _, _ => (false, s)
  | .publish rev d =>
    if rev = s.epoch ∧ s.data.time ≤ d.time then
      let next := if supported a d then s.phase else Phase.reopened
      (true, {s with epoch := s.epoch + 1, data := d, phase := next})
    else (false, s)
  | .notify =>
    (true, {s with phase := if supported a s.data then s.phase else .reopened})

def spec (a : Claim) (s : View) (i : Call) : (Bool × View) × View :=
  let result := decideCall a s i
  (result, result.2)

structure Safe (a : Claim) (s : View) : Prop where
  pending : s.phase = .pending → s.receipt = none
  approved : s.phase = .approved → s.receipt.isSome = true ∧ supported a s.data = true
  tickets : ∀ i n, s.copies i = some n → n ≤ s.epoch ∧
    (n = s.epoch → s.phase ≠ .reopened ∧ supported a s.data = true)

variable {a : Claim} {s : View}

theorem start (a : Claim) (d : Temporal.Snapshot) : Safe a (initial d) := by
  constructor <;> simp [initial]

theorem maintained (h : Safe a s) (i : Call) : Safe a (spec a s i).2 := by
  change Safe a (decideCall a s i).2
  cases i with
  | read k =>
    refine ⟨h.pending, h.approved, ?_⟩
    intro j n
    simp only [decideCall]
    split
    · split
      · rename_i ok
        simp at ok
        intro e
        cases e
        exact ⟨Nat.le_refl _, fun _ => ⟨by simp [ok.1], ok.2⟩⟩
      · simp
    · exact h.tickets j n
  | commit k valid =>
    simp only [decideCall]
    split
    · split
      · rename_i ok
        simp only [permitted, Bool.and_eq_true] at ok
        refine ⟨by simp, fun _ => ⟨rfl, ok.2⟩, ?_⟩
        intro j n hj
        simp only at hj
        split at hj
        · contradiction
        · have held := h.tickets j n hj
          exact ⟨held.1, fun e => ⟨by simp, (held.2 e).2⟩⟩
      · refine ⟨h.pending, h.approved, ?_⟩
        intro j n hj
        simp only at hj
        split at hj
        · contradiction
        · exact h.tickets j n hj
    · exact h
  | publish rev d =>
    simp only [decideCall]
    split
    · refine ⟨?_, ?_, ?_⟩
      · split
        · exact h.pending
        · simp
      · split
        · rename_i ok
          exact fun e => ⟨(h.approved e).1, ok⟩
        · simp
      · intro j n hj
        have le := (h.tickets j n hj).1
        exact ⟨Nat.le.step le, fun eq => False.elim ((Nat.ne_of_lt (Nat.lt_succ_of_le le)) eq)⟩
    · exact h
  | notify =>
    simp only [decideCall]
    split
    · exact h
    · rename_i no
      refine ⟨by simp, by simp, ?_⟩
      intro j n hj
      have held := h.tickets j n hj
      exact ⟨held.1, fun e => False.elim (no (held.2 e).2)⟩

/-- All stale copies must fail. A current copy can only be held in a
supported pending review without a receipt or after another reviewer won. -/
def sufficient (q : Query) : Bool :=
  q.ceiling.isNone && q.assignment != .deferred &&
    [false, true].all fun zero =>
      q.selects true zero .pending false && !q.selects true zero .approved true &&
        [Phase.pending, .approved, .reopened].all fun phase =>
          [false, true].all fun spent => !q.selects false zero phase spent

theorem commitDecision {q : Query} (ok : sufficient q = true) (h : Safe a s)
    {k n : Nat} (held : s.copies k = some n) :
    q.writes s.epoch n s.phase s.receipt.isSome = permitted a s n := by
  simp only [sufficient, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at ok
  have both (b : Bool) : b ∈ [false,true] := by cases b <;> decide
  have tests := ok.2 _ (both (s.epoch == 0))
  unfold Query.writes
  rw [Option.isNone_iff_eq_none.mp ok.1.1]
  by_cases eq : n = s.epoch
  · obtain ⟨live, yes⟩ := (h.tickets k n held).2 eq
    cases ph : s.phase with
    | pending => simp [permitted, eq, ph, h.pending ph, yes, tests.1.1]
    | approved => simp [permitted, eq, ph, (h.approved ph).1, tests.1.2]
    | reopened => exact False.elim (live ph)
  · have phases : s.phase ∈ [Phase.pending, .approved, .reopened] := by cases s.phase <;> decide
    have stale := tests.2 _ phases _ (both s.receipt.isSome)
    have f : (s.epoch == n) = false := by simp [Ne.symm eq]
    have g : (n == s.epoch) = false := by simp [eq]
    simp [permitted, f, g, stale]

theorem agreement {q : Query} (ok : sufficient q = true) (h : Safe a s) (i : Call) :
    rows a q s i = spec a s i := by
  have imm : (q.assignment != .deferred) = true := by
    simp only [sufficient, Bool.and_eq_true] at ok
    exact ok.1.2
  suffices e : relational a q s i = decideCall a s i by simp only [UniversalReview.rows, spec, e]
  cases i with
  | read k =>
    simp [relational, decideCall, meaning]
    rfl
  | commit k valid =>
    cases hc : s.copies k with
    | none => simp [relational, decideCall, hc]
    | some n =>
      cases valid
      · simp [relational, decideCall, hc]
      · simp only [relational, decideCall, hc, commitDecision ok h hc]
        split
        · rename_i yes
          have key : n = s.epoch := by
            simp only [permitted, Bool.and_eq_true, beq_iff_eq] at yes
            exact yes.1.1.1
          rw [key]
          rfl
        · rfl
  | publish rev d =>
    cases hs : supported a d <;> simp [relational, decideCall, meaning, imm, hs]
  | notify => simp [relational, decideCall, meaning]

def RowsOK (a : Claim) (q : Query) := ∀ d, Meets (spec a) (rows a q) (initial d) (initial d)

def StreamOK (a b : Claim) (p : SemanticReview.Policy) :=
  ∀ d, Meets (spec a) (stream a b p d) (initial d) []

theorem verified (a : Claim) {q : Query} (ok : sufficient q = true) : RowsOK a q :=
  fun d => inductive_check _ _ (Safe a) (fun _ h i => maintained h i)
    (fun _ h i => agreement ok h i) (start a d)

theorem paired {b : Claim} {q : Query} {p : SemanticReview.Policy} (eq : EquivalentReview a b q p) :
    RowsOK a q ↔ StreamOK a b p :=
  forall_congr' fun d => transfer (eq d)

abbrev Observation := Bool × Phase × Option (Nat × Nat)

def summary (out : Bool × View) : Observation :=
  (out.1, out.2.phase, out.2.receipt)

inductive Operation where
  | withdraw | republish | read (actor : Nat) | commit (actor : Nat)

inductive Violation where
  | delayedReopen | stale | overwrite | refusal
  deriving DecidableEq

structure Witness where
  path : List Operation
  required : List Observation
  actual : List Observation
  cause : Violation

def script (rev : Nat) (d : Temporal.Snapshot) : List Operation → List Call
  | [] => []
  | .read k :: xs => .read k :: script rev d xs
  | .commit k :: xs => .commit k true :: script rev d xs
  | .republish :: xs => .publish rev d :: script (rev+1) d xs
  | .withdraw :: xs =>
    let lost := {d with evidence := {d.evidence with right := none}}
    .publish rev lost :: script (rev+1) lost xs

/-- Check the final operation and its observable consequence, including
receipt identity. Earlier observations must agree. -/
def explains (w : Witness) : Bool :=
  let prior := w.required.dropLast
  prior == w.actual.dropLast &&
    match w.path.getLast?, w.required.getLast?, w.actual.getLast?, w.cause with
    | some .withdraw, some (true, .reopened, _), some (true, phase, _), .delayedReopen =>
        phase != .reopened
    | some (.commit k), some (true, .approved, some (j, _)), some (false, _, none), .refusal =>
        j == k
    | some (.commit k), some (false, _, some old), some (true, _, some new), .overwrite =>
        new.1 == k && old != new
    | some (.commit k), some (false, _, none), some (true, _, some (j, n)), .stale =>
        j == k && decide (n < (w.path.filter fun op => match op with
          | .republish | .withdraw => true
          | _ => false).length)
    | _, _, _, _ => false

def reproduced (a : Claim) (q : Query) (w : Witness) :=
  let d := opening a
  let xs := script 0 d w.path
  decide ((trace (rows a q) (initial d) xs).map summary = w.actual) &&
    decide ((trace (spec a) (initial d) xs).map summary = w.required) &&
    decide (w.actual ≠ w.required) && explains w

theorem refuted {q : Query} {w : Witness} (h : reproduced a q w = true) : ¬ RowsOK a q := by
  simp only [reproduced, Bool.and_eq_true, decide_eq_true_eq] at h
  intro ok
  have diff : (trace (rows a q) (initial (opening a)) (script 0 (opening a) w.path)).map summary ≠
      (trace (spec a) (initial (opening a)) (script 0 (opening a) w.path)).map summary := by
    rw [h.1.1.1, h.1.1.2]
    exact h.1.2
  exact counterexample summary _ diff (ok (opening a))

abbrev Verdict := Option Witness

def check (a : Claim) (t : UniversalReview.Pair) : Verdict → Bool
  | none => sufficient t.1
  | some w => reproduced a t.1 w

def conclusion (a b : Claim) (t : UniversalReview.Pair) : Verdict → Prop
  | none => RowsOK a t.1 ∧ StreamOK a b t.2
  | some w => reproduced a t.1 w = true ∧ ¬ RowsOK a t.1 ∧ ¬ StreamOK a b t.2

theorem classify (a b : Claim) (pairs : List UniversalReview.Pair) (verdicts : List Verdict)
    (eq : ∀ t ∈ pairs, EquivalentReview a b t.1 t.2)
    (valid : (pairs.zip verdicts).all (fun x => check a x.1 x.2) = true)
    (complete : pairs.length = verdicts.length) :
    pairs.length = verdicts.length ∧ ∀ x ∈ pairs.zip verdicts, conclusion a b x.1 x.2 := by
  refine ⟨complete, ?_⟩
  rintro ⟨t, v⟩ hx
  have same := paired (eq t (List.of_mem_zip hx).1)
  have ok : check a t v = true := List.all_eq_true.mp valid _ hx
  cases v with
  | none =>
    have yes : RowsOK a t.1 := verified a ok
    exact ⟨yes, same.mp yes⟩
  | some w =>
    have no : ¬ RowsOK a t.1 := refuted (w := w) ok
    exact ⟨ok, no, fun h => no (same.mpr h)⟩

/-- A control pair outside the catalog disagrees. Check the uncapped event
policy against the contract independently of the capped SQL witness. -/
def canonical : Query := ⟨true, [.pending], true, .direct, none⟩

theorem controlCorrect (a b : Claim) : StreamOK a b control :=
  (paired (universal a b (q := canonical) (p := control) (by decide +kernel))).mp
    (verified a (by decide +kernel))

end ReviewContract
