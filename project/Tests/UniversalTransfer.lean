import AssuranceLean.UniversalTransfer
import Tests.SemanticTransfer

set_option warningAsError true

open Assurance Assurance.UniversalTransfer ClaimExamples SemanticReview

namespace UniversalReview

/-- Only the three persistent phases are representable after creation. -/
inductive Phase where
  | pending | approved | reopened
  deriving DecidableEq

def Phase.temporal : Phase → Temporal.Phase
  | .pending => .pending
  | .approved => .approved
  | .reopened => .reopened

inductive Clause where
  | unspent | pending | unapproved | current | initial

def Clause.sql : Clause → String
  | .unspent => " AND NOT EXISTS (SELECT 1 FROM tx_receipt r WHERE r.id=c.id)"
  | .pending => " AND c.phase='pending'"
  | .unapproved => " AND c.phase<>'approved'"
  | .current => " AND c.current=k.revision"
  | .initial => " AND c.current=0"

inductive Assignment where
  | direct | numbered | deferred
  deriving DecidableEq

/-- A typed, closed SQL fragment. Unrecognized statements cannot be certified.
The optional upper bound is used only in the counterexample search. -/
structure Query where
  joinCurrent : Bool
  filters : List Clause
  preserve : Bool
  assignment : Assignment
  ceiling : Option Nat := none

def Query.sql (q : Query) : KnowledgeTransfer.SQL :=
  let cap := q.ceiling.elim "" fun n => " AND c.current<=" ++ toString n
  let action := if q.preserve then "NOTHING" else
    "UPDATE SET actor=excluded.actor,revision=excluded.revision"
  let insert := "INSERT INTO tx_receipt SELECT c.id,k.actor,k.revision FROM tx_case c " ++
    "JOIN tx_copy k ON c.id=k.id" ++ (if q.joinCurrent then Clause.current.sql else "") ++
    " WHERE c.id=? AND k.actor=? AND k.token_hash=?" ++
    String.join (q.filters.map Clause.sql) ++ cap ++ " ON CONFLICT(id) DO " ++ action
  (insert, match q.assignment with
    | .direct => "UPDATE tx_case SET current=?,phase=? WHERE id=?"
    | .numbered => "UPDATE tx_case SET current=?1,phase=?2 WHERE id=?3"
    | .deferred => "UPDATE tx_case SET current=?1 WHERE id=?3")

def Query.selects (q : Query) (same zero : Bool) (phase : Phase) (spent : Bool) : Bool :=
  (!q.joinCurrent || same) && (q.filters.all fun
    | .unspent => !spent
    | .pending => phase == .pending
    | .unapproved => phase != .approved
    | .current => same
    | .initial => zero) && (!q.preserve || !spent)

def Query.writes (q : Query) (epoch ticket : Nat) (phase : Phase) (spent : Bool) :=
  q.ceiling.all (epoch ≤ ·) && q.selects (epoch == ticket) (epoch == 0) phase spent

def classes := [(true, true), (true, false), (false, false)]

def certified (q : Query) (p : Policy) : Bool :=
  q.ceiling.isNone && (q.assignment != .deferred) == p.immediate &&
    classes.all fun t => [Phase.pending, .approved, .reopened].all fun phase =>
      [false, true].all fun spent =>
        q.selects t.1 t.2 phase spent == accepts p t.1 t.2 phase.temporal spent

theorem writes_iff {q : Query} {p : Policy} (h : certified q p = true)
    (epoch ticket : Nat) (ht : ticket ≤ epoch) (phase : Phase) (spent : Bool) :
    q.writes epoch ticket phase spent = allows p epoch (some ticket) phase.temporal spent := by
  simp only [certified, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  have mem : (epoch == ticket, epoch == 0) ∈ classes := by
    by_cases z : epoch = 0
    · have : ticket = 0 := by omega
      simp [classes, z, this]
    · by_cases e : epoch = ticket <;> simp [classes, z, e] <;> grind
  have hp : phase ∈ [Phase.pending, .approved, .reopened] := by cases phase <;> decide
  have hb : spent ∈ [false, true] := by cases spent <;> decide
  have cap := Option.isNone_iff_eq_none.mp h.1.1
  unfold Query.writes
  rw [cap, h.2 _ mem phase hp spent hb]
  rfl

/-- Transpose the two distinguished values bijectively. Other values,
missing records, keys and time are untouched. Views use source coordinates. -/
def swapValue (x y v : Nat) : Nat := if v = x then y else if v = y then x else v

theorem involution (x y v : Nat) : swapValue y x (swapValue x y v) = v := by
  unfold swapValue
  grind

/-- Extend the previous two-point role map to all natural values by
permutations. Prioritize the expected value if a claim aliases its roles. -/
def shift (x y u v n : Nat) :=
  let z := swapValue x y n
  let alt := swapValue x y u
  if alt = y ∨ v = y then z else swapValue alt v z

theorem role (x y u v n : Nat) : shift x y u v n = y ↔ n = x := by
  have hx : swapValue x y n = y ↔ n = x := by unfold swapValue; grind
  unfold shift
  dsimp only
  split
  · exact hx
  · rw [← hx]
    have fixed (j k z : Nat) (h : ¬ (j = y ∨ k = y)) :
        swapValue j k z = y ↔ z = y := by unfold swapValue; grind
    exact fixed _ _ _ (by assumption)

def translate (a b : Claim) (d : Temporal.Snapshot) : Temporal.Snapshot :=
  let change (x y u v : Nat) (r : EvidenceCandidates.Record) :=
    {r with value := shift x y u v r.value}
  ⟨⟨d.evidence.left.map (change a.expected.1 b.expected.1 a.other.1 b.other.1),
    d.evidence.right.map (change a.expected.2 b.expected.2 a.other.2 b.other.2)⟩, d.time⟩

theorem alternates : shift 1 8 2 9 2 = 9 ∧ shift 12 42 13 41 13 = 41 ∧
    shift 8 1 9 2 9 = 2 ∧ shift 42 12 41 13 41 = 13 := by decide +kernel

theorem support (a b : Claim) (d : Temporal.Snapshot) :
    Temporal.supported b (translate a b d) = Temporal.supported a d := by
  rcases d with ⟨⟨l, r⟩, t⟩
  apply Bool.eq_iff_iff.mpr
  cases l <;> cases r <;> simp [Temporal.supported, translate, joined]
  simp [Prod.ext_iff, role]
  intros
  exact ⟨of_decide_eq_true, decide_eq_true⟩

structure View where
  phase : Phase
  epoch : Nat
  data : Temporal.Snapshot
  copies : Nat → Option Nat
  receipt : Option (Nat × Nat)

def initial (d : Temporal.Snapshot) : View := ⟨.pending, 0, d, fun _ => none, none⟩

inductive Call where
  | read (actor : Nat)
  | commit (actor : Nat) (authentic : Bool)
  | publish (expected : Nat) (data : Temporal.Snapshot)
  | notify

def put (s : View) (a : Nat) (v : Option Nat) : Nat → Option Nat :=
  fun i => if i = a then v else s.copies i

/-- Direct update of the head, reviewer copies and unique receipt. -/
def relational (a : Claim) (q : Query) (s : View) : Call → Bool × View
  | .read i =>
    let ok := s.phase == .pending && Temporal.supported a s.data
    (ok, {s with copies := put s i (if ok then some s.epoch else none)})
  | .commit i valid =>
    match s.copies i, valid with
    | some n, true =>
      let consumed := {s with copies := put s i none}
      if q.writes s.epoch n s.phase s.receipt.isSome then
        (true, {consumed with receipt := some (i, n), phase := .approved})
      else (false, consumed)
    | _, _ => (false, s)
  | .publish rev d =>
    if rev = s.epoch ∧ s.data.time ≤ d.time then
      let phase := if q.assignment != .deferred && !Temporal.supported a d then Phase.reopened else s.phase
      (true, {s with epoch := s.epoch + 1, data := d, phase})
    else (false, s)
  | .notify =>
    (true, {s with phase := if Temporal.supported a s.data then s.phase else .reopened})

inductive Event where
  | read (i : Nat) (copy : Option Nat)
  | commit (i issued : Nat) (won : Bool)
  | published (d : Temporal.Snapshot) (reopen : Bool)
  | notified (reopen : Bool)
  | ignored

def applyEvent (s : View) : Event → View
  | .read i v => {s with copies := put s i v}
  | .commit i n won =>
    {s with copies := put s i none, phase := if won then .approved else s.phase,
            receipt := if won then some (i, n) else s.receipt}
  | .published d reopen =>
    {s with epoch := s.epoch + 1, data := d, phase := if reopen then .reopened else s.phase}
  | .notified reopen => {s with phase := if reopen then .reopened else s.phase}
  | .ignored => s

def emit (a b : Claim) (p : Policy) (s : View) : Call → Bool × Event
  | .read i =>
    let ok := s.phase == .pending && Temporal.supported b (translate a b s.data)
    (ok, .read i (if ok then some s.epoch else none))
  | .commit i valid =>
    match s.copies i, valid with
    | some n, true =>
      let won := allows p s.epoch (some n) s.phase.temporal s.receipt.isSome
      (won, .commit i n won)
    | _, _ => (false, .ignored)
  | .publish rev d =>
    if rev = s.epoch ∧ s.data.time ≤ d.time then
      (true, .published d (p.immediate && !Temporal.supported b (translate a b d)))
    else (false, .ignored)
  | .notify => (true, .notified (!Temporal.supported b (translate a b s.data)))

def project (d : Temporal.Snapshot) (log : List Event) := log.foldl applyEvent (initial d)

def rows (a : Claim) (q : Query) (s : View) (i : Call) : (Bool × View) × View :=
  let result := relational a q s i
  (result, result.2)

def stream (a b : Claim) (p : Policy) (d : Temporal.Snapshot) (log : List Event) (i : Call) :
    (Bool × View) × List Event :=
  let result := emit a b p (project d log) i
  let next := log ++ [result.2]
  ((result.1, project d next), next)

def Valid (s : View) : Prop := ∀ i n, s.copies i = some n → n ≤ s.epoch

theorem invariant (s : View) (h : Valid s) (a : Claim) (q : Query) (i : Call) :
    Valid (relational a q s i).2 := by
  intro actor n
  cases i with
  | read i =>
    simp only [relational, put]
    split
    · split <;> simp <;> omega
    · exact h actor n
  | commit i valid =>
    simp only [relational]
    split
    · split <;> simp only [put] <;> split <;> first | exact h actor n | simp
    · exact h actor n
  | publish rev d =>
    simp only [relational]
    split
    · exact fun e => Nat.le.step (h actor n e)
    · exact h actor n
  | notify => exact h actor n

theorem one (a b : Claim) {q : Query} {p : Policy} (ok : certified q p = true)
    (s : View) (hv : Valid s) (i : Call) :
    relational a q s i = ((emit a b p s i).1, applyEvent s (emit a b p s i).2) := by
  have immediate : (q.assignment != .deferred) = p.immediate := by
    simp only [certified, Bool.and_eq_true, beq_iff_eq] at ok
    exact ok.1.2
  cases i with
  | read i => simp [relational, emit, support, applyEvent]
  | commit i valid =>
    cases hc : s.copies i with
    | none => simp [relational, emit, hc, applyEvent]
    | some n =>
      cases valid
      · simp [relational, emit, hc, applyEvent]
      · simp only [relational, emit, hc, writes_iff ok s.epoch n (hv i n hc), applyEvent]
        split <;> simp_all
  | publish rev d =>
    simp only [relational, emit, support, immediate]
    split <;> rfl
  | notify =>
    cases hs : Temporal.supported a s.data <;> simp [relational, emit, support, applyEvent, hs]

def EquivalentReview (a b : Claim) (q : Query) (p : Policy) :=
  ∀ d, Equivalent (rows a q) (stream a b p d) (initial d) []

theorem universal (a b : Claim) {q : Query} {p : Policy} (ok : certified q p = true) :
    EquivalentReview a b q p := by
  intro d
  apply of_simulation _ _ (fun s log => Valid s ∧ project d log = s)
  · intro s log h i
    have eq := one a b ok s h.1 i
    have next : project d (log ++ [(emit a b p s i).2]) = (relational a q s i).2 := by
      rw [eq]
      simp only [project, List.foldl_append, List.foldl_cons, List.foldl_nil] at *
      rw [show log.foldl applyEvent (initial d) = s from h.2]
    simp only [rows, stream, h.2, next]
    have reply := congrArg Prod.fst eq
    exact ⟨Prod.ext reply rfl, invariant s h.1 a q i, trivial⟩
  · exact ⟨by simp [Valid, initial], rfl⟩


abbrev Pair := Query × Policy

def boundTo (pairs : List Pair) (links : List SemanticReview.Match)
    (outputs : List SemanticReview.Candidate) : Bool :=
  !pairs.isEmpty && pairs.length == links.length &&
    (pairs.zip links).all fun ((q, p), m) =>
      q.sql == m.sql && outputs[m.slot]?.any fun d => decide (d.policy = p)

theorem allHistories (a b : Claim) (pairs : List Pair)
    (h : pairs.all (fun t => certified t.1 t.2) = true) :
    ∀ t ∈ pairs, EquivalentReview a b t.1 t.2 :=
  fun t ht => universal a b (List.all_eq_true.mp h t ht)

def control : Policy := ⟨[.moved, .spent, .approved, .reopened], true⟩

def capped (n : Nat) : Query := ⟨true, [.pending], true, .direct, some n⟩

def probeSQL (q : Query) : Probe → Bool
  | .commit epoch ticket phase spent =>
    let status : Phase := match phase with
      | .approved => .approved
      | .reopened => .reopened
      | _ => .pending
    ticket.any fun n => q.writes epoch n status spent
  | .update phase valid => phase == .reopened || (q.assignment != .deferred && !valid)

theorem blindSpot : probes.map (probeSQL (capped 2)) = probes.map (observe control) ∧
    certified (capped 2) control = false := by decide +kernel

def opening (a : Claim) : Temporal.Snapshot :=
  ⟨⟨some ⟨1, a.expected.1⟩, some ⟨1, a.expected.2⟩⟩, 16⟩

def calls (a : Claim) (n : Nat) : List Call :=
  (List.range n).map (fun i => Call.publish i (opening a)) ++ [.read 0, .commit 0 true]

def answers (a b : Claim) (q : Query) (p : Policy) (n : Nat) :=
  let d := opening a
  let xs := calls a n
  ((trace (rows a q) (initial d) xs).map Prod.fst,
   (trace (stream a b p d) [] xs).map Prod.fst)

theorem witness (a b : Claim) (q : Query) (p : Policy) (n : Nat)
    (h : (answers a b q p n).1 ≠ (answers a b q p n).2) : ¬ EquivalentReview a b q p := by
  intro eq
  exact h (congrArg (List.map Prod.fst) (eq (opening a) (calls a n)))

end UniversalReview
