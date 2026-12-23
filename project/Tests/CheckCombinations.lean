import AssuranceLean.CheckCombinations
import Tests.RequirementGeneration

set_option warningAsError true
open Assurance Assurance.CheckCombinations ClaimExamples UniversalReview
open ReviewContract InspectReview RepairReview SemanticReview GuardReview

namespace CombinedReview

inductive Location where
  | original (s : Site)
  | backup (b : Backup)
  deriving DecidableEq

def roles := [Backup.revision, .pending, .receipt]

def protects : Location → Option Backup
  | .backup b => some b
  | .original s => match s with
    | .joinCurrent | .whereCurrent | .moved => some .revision
    | .wherePending | .reopened => some .pending
    | .whereUnspent | .preserve | .spent => some .receipt
    | .whereUnapproved | .approved | .intact => none

def catalog (src : Implementation) (bs : List Backup) : Catalog Location Backup :=
  ⟨(sites src).map .original ++ bs.map .backup, roles, protects⟩

def keep (lost restored : List Location) (l : Location) : Bool :=
  !lost.contains l || restored.contains l

def passes (i : Input) : Location → Bool
  | .original s => test s i
  | .backup b => gate i.same i.phase i.spent b

def conjunction (live : Location → Bool) (i : Input) (l : Location) :=
  !live l || passes i l

/-- Filter each original site, retaining the actual SQL conflict behavior
and event veto semantics. Backups are masked separately. -/
def mask (live : Location → Bool) : Implementation → Implementation
  | .sql q => .sql {q with
      joinCurrent := q.joinCurrent && live (.original .joinCurrent)
      filters := q.filters.filter fun c => (clause c).all (fun s => live (.original s))
      preserve := q.preserve && live (.original .preserve)}
  | .log p => .log {p with
      vetoes := p.vetoes.filter fun v => (veto v).all (fun s => live (.original s))}

def supportedShape : Implementation → Bool
  | .sql q => q.ceiling.isNone && q.filters.all fun c => (clause c).isSome
  | .log p => p.vetoes.all fun v => (veto v).isSome

def args (v : View) (n : Nat) : Input :=
  ⟨n == v.epoch, v.phase, v.receipt.isSome, true⟩

def sqlAtom (i : Input) (zero : Bool) : Clause → Bool
  | .unspent => !i.spent
  | .pending => i.phase == .pending
  | .unapproved => i.phase != .approved
  | .current => i.same
  | .initial => zero

def vetoAtom (i : Input) (zero : Bool) : Veto → Bool
  | .moved => !i.same
  | .later => !zero
  | .spent => i.spent
  | .approved => i.phase.temporal == .approved
  | .reopened => i.phase.temporal == .reopened

theorem sameAll {α : Type} {xs : List α} {f g : α → Bool}
    (h : ∀ x ∈ xs, f x = g x) : xs.all f = xs.all g := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  exact forall_congr' fun x => forall_congr' fun hx => by rw [h x hx]

theorem clauses (live : Location → Bool) (i : Input) (z : Bool) (cs : List Clause)
    (ok : cs.all (fun c => (clause c).isSome) = true) :
    (cs.filter fun c => (clause c).all (fun s => live (.original s))).all (sqlAtom i z) =
    (cs.filterMap clause).all (fun s => conjunction live i (.original s)) := by
  rw [List.all_filter, List.all_filterMap]
  apply sameAll
  intro c h
  have := List.all_eq_true.mp ok c h
  cases c <;> first | rfl | contradiction

theorem vetoes (live : Location → Bool) (i : Input) (z : Bool) (vs : List Veto)
    (ok : vs.all (fun v => (veto v).isSome) = true) :
    (!(vs.filter fun v => (veto v).all (fun s => live (.original s))).any (vetoAtom i z)) =
    (vs.filterMap veto).all (fun s => conjunction live i (.original s)) := by
  have neg {α : Type} (l : List α) (f : α → Bool) : (!l.any f) = l.all (fun x => !f x) := by
    rw [List.all_eq_not_any_not]; simp
  rw [neg, List.all_filter, List.all_filterMap]
  apply sameAll
  intro v h
  have := List.all_eq_true.mp ok v h
  have ap : (i.phase.temporal == .approved) = (i.phase == .approved) := by cases i.phase <;> rfl
  have re : (i.phase.temporal == .reopened) = (i.phase == .reopened) := by cases i.phase <;> rfl
  cases v <;> first | contradiction | simp [veto, vetoAtom, conjunction, passes, test, ap, re]
  all_goals rfl

theorem original (src : Implementation) (ok : supportedShape src = true)
    (live : Location → Bool) (i : Input) (z : Bool) :
    decision (mask live src) i.same z i.phase i.spent =
      (sites src).all fun s => conjunction live i (.original s) := by
  cases src with
  | log p => exact vetoes live i z p.vetoes ok
  | sql q =>
    simp only [supportedShape, Bool.and_eq_true] at ok
    change ((! (q.joinCurrent && live (.original .joinCurrent)) || i.same) &&
      (q.filters.filter fun c => (clause c).all (fun s => live (.original s))).all (sqlAtom i z) &&
      (!(q.preserve && live (.original .preserve)) || !i.spent)) = _
    rw [clauses live i z _ ok.2]
    cases hj : q.joinCurrent <;> cases hp : q.preserve <;>
      simp [sites, hj, hp, List.all_append, conjunction, passes, test, Bool.and_assoc]

def enabled (bs : List Backup) (live : Location → Bool) :=
  bs.filter fun b => live (.backup b)

theorem bridgeVote (a : Claim) (src : Implementation) (bs : List Backup)
    (live : Location → Bool) (v : View) (k n : Nat) (held : v.copies k = some n)
    (ok : supportedShape src = true) :
    (vote a (mask live src) v k &&
      (enabled bs live).all (gate (n == v.epoch) v.phase v.receipt.isSome)) =
    (catalog src bs).locations.all (conjunction live (args v n)) := by
  have cap : uncapped (mask live src) = true := by
    cases src <;> simp_all [supportedShape, uncapped, mask]
  have ident : withoutSite .intact (mask live src) = mask live src := by
    have c (x : Clause) : (clause x != some .intact) = true := by cases x <;> rfl
    have p (x : Veto) : (veto x != some .intact) = true := by cases x <;> rfl
    have all {α : Type} (xs : List α) : xs.filter (fun _ => true) = xs :=
      List.filter_eq_self.mpr (by simp)
    cases mask live src <;> simp [withoutSite, c, p, all,
      show (Site.intact != .joinCurrent) = true by rfl, show (Site.intact != .preserve) = true by rfl]
  have eq := corresponds a _ .intact (enabled bs live) _ _ _ held cap
  rw [ident] at eq
  rw [← eq]
  unfold admits
  dsimp only
  rw [show decision (mask live src) (n == v.epoch) (v.epoch == 0) v.phase v.receipt.isSome = _
    from original src ok live (args v n) (v.epoch == 0)]
  simp only [catalog, List.all_append, List.all_map, Function.comp_def]
  simp only [enabled, List.all_filter]
  rfl

def locations : List Location :=
  [Site.intact, .joinCurrent, .whereCurrent, .wherePending, .whereUnapproved,
   .whereUnspent, .preserve, .moved, .spent, .approved, .reopened].map .original ++
  roles.map .backup

theorem listed (x : Location) : x ∈ locations := by
  cases x with
  | original s => cases s <;> decide
  | backup b => cases b <;> decide

/-- A single observed history isolates one obligation across all programs.
Every check outside its cut passes at that history. -/
def isolates (a : Claim) (b : Backup) (w : GuardReview.Witness) :=
  let v := afterHistory a (opening a) w.path
  decide (v.copies 1 = some w.issued ∧ v.epoch = w.epoch ∧ v.phase = w.phase ∧
    v.receipt.isSome = w.spent) && !permitted a v w.issued &&
  locations.all fun x => passes (args v w.issued) x == (protects x != some b)

def VerifiedTraces (a : Claim) (ws : Backup → GuardReview.Witness) :=
  roles.all fun b => isolates a b (ws b)

def Correct (a : Claim) (src : Implementation) (bs : List Backup)
    (lost restored : List Location) :=
  let live := keep lost restored
  ∀ d xs k n, let v := afterHistory a d xs
              v.copies k = some n →
                (vote a (mask live src) v k &&
                 (enabled bs live).all (gate (n == v.epoch) v.phase v.receipt.isSome)) =
                  permitted a v n

variable {a : Claim} {src : Implementation} {bs : List Backup}
  {lost restored : List Location} {ws : Backup → GuardReview.Witness}

theorem survivesLocation (x : Location) : keep lost restored x = true ↔
    x ∉ lost ∨ x ∈ restored := by simp [keep]

theorem necessary (ok : supportedShape src = true) (w : VerifiedTraces a ws = true)
    (h : Correct a src bs lost restored) : Covered (catalog src bs) lost restored := by
  intro b hb
  have pin := List.all_eq_true.mp w b hb
  simp only [isolates, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true,
    beq_iff_eq] at pin
  obtain ⟨⟨⟨held, _⟩, denied⟩, others⟩ := pin
  have eq := h (opening a) (ws b).path 1 (ws b).issued held
  rw [bridgeVote a src bs _ _ _ _ held ok, denied] at eq
  apply Classical.byContradiction
  intro none
  apply Bool.false_ne_true
  rw [← eq]
  apply List.all_eq_true.mpr
  intro x hx
  simp only [conjunction, Bool.or_eq_true, Bool.not_eq_true', others x (listed x), bne_iff_ne]
  by_cases same : protects x = some b
  · left
    apply Bool.eq_false_iff.mpr
    exact fun live => none ⟨x, (inCut _).mpr ⟨hx, same⟩, (survivesLocation x).mp live⟩
  · exact Or.inr same

theorem necessaryInput (x : Location) (i : Input) (ok : passes i x = true) :
    (protects x = some .revision → i.same = true) ∧
    (protects x = some .pending → i.phase ≠ .reopened) ∧
    (protects x = some .receipt → i.spent = false) := by
  cases x with
  | original s => cases s <;> simp_all [passes, protects, test]
  | backup b => cases b <;> simp_all [passes, protects, gate]

theorem permittedInput (x : Location) (i : Input) (same : i.same = true)
    (pending : i.phase = .pending) (fresh : i.spent = false) :
    passes i x = true := by
  cases x with
  | original s => cases s <;> simp [passes, test, same, pending, fresh] <;> rfl
  | backup b => cases b <;> simp [passes, gate, same, pending, fresh]

theorem sufficient (ok : supportedShape src = true)
    (h : Covered (catalog src bs) lost restored) : Correct a src bs lost restored := by
  intro d xs k n v held
  let live := keep lost restored
  have state : Holds a GuardReview.reference v := reachable a d xs
  rw [bridgeVote a src bs live v k n held ok, normal state held]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true']
  constructor
  · intro accepted
    have guard (b : Backup) : ∃ x, protects x = some b ∧ passes (args v n) x = true := by
      obtain ⟨x, hx, kept⟩ := h b (by change b ∈ roles; cases b <;> decide)
      obtain ⟨mem, role⟩ := (inCut _).mp hx
      have active : live x = true := (survivesLocation x).mpr kept
      have yes := accepted x mem
      simp only [conjunction, active, Bool.not_true, Bool.false_or] at yes
      exact ⟨x, role, yes⟩
    obtain ⟨r, hr, ar⟩ := guard .revision
    obtain ⟨p, hp, ap⟩ := guard .pending
    obtain ⟨t, ht, aticket⟩ := guard .receipt
    have same : (n == v.epoch) = true := (necessaryInput r _ ar).1 hr
    have notOpen : v.phase ≠ .reopened := (necessaryInput p _ ap).2.1 hp
    have fresh : v.receipt.isSome = false := (necessaryInput t _ aticket).2.2 ht
    refine ⟨⟨by simpa using same, ?_⟩, fresh⟩
    cases ph : v.phase with
    | pending => rfl
    | approved => simp [InspectReview.approved state ph] at fresh
    | reopened => contradiction
  · rintro ⟨⟨same, pending⟩, fresh⟩ x _
    have yes := permittedInput x (args v n) (by simp [args, same]) pending fresh
    simp [conjunction, yes]

def ready (c : Catalog Location Backup) :=
  decide c.locations.Nodup && roles.all (fun b => !(cut c b).isEmpty)

def hit (c : Catalog Location Backup) (missing restored : List Location) :=
  (gaps c missing).all fun b => (cut c b).any (restored.contains ·)

theorem hit_iff (c : Catalog Location Backup) :
    hit c lost restored = true ↔ Covered c lost restored := by
  simp only [hit, List.all_eq_true, List.any_eq_true, List.contains_iff_mem, criterion]

def smallest (a : Claim) (src : Implementation) (bs : List Backup) (lost : List Location) :=
  ¬ Correct a src bs lost [] ∧
    ∀ sub, sub ⊆ lost → ¬ lost ⊆ sub → Correct a src bs sub []

/-- The same proof covers the catalog before and after hardening.
A repair restores a subset of missing locations, at unit cost each. -/
def Certified (a : Claim) (src : Implementation) (bs : List Backup) :=
  let c := catalog src bs
  ∀ missing,
    (smallest a src bs missing ↔
      ∃ b ∈ roles, cut c b ⊆ missing ∧ missing ⊆ cut c b) ∧
    (∀ es, Correct a src bs missing es ↔ hit c missing es = true) ∧
    (¬ Correct a src bs missing [] ↔ ∃ b ∈ roles, cut c b ⊆ missing) ∧
    choose c missing ⊆ missing ∧ Correct a src bs missing (choose c missing) ∧
    (choose c missing).length = (gaps c missing).length ∧
    ∀ es, Correct a src bs missing es → (gaps c missing).length ≤ es.length

theorem verified (ok : supportedShape src = true) (w : VerifiedTraces a ws = true)
    (full : ready (catalog src bs) = true) : Certified a src bs := by
  let c := catalog src bs
  have iff (xs es) : Correct a src bs xs es ↔ Covered c xs es :=
    ⟨necessary ok w, sufficient ok⟩
  have intact : Covered c [] [] := by
    intro b hb
    simp only [ready, Bool.and_eq_true] at full
    have present : (!(cut c b).isEmpty) = true := List.all_eq_true.mp full.2 b hb
    cases h : cut c b with
    | nil => simp [h] at present
    | cons x xs => exact ⟨x, by simp, by simp⟩
  intro missing
  obtain ⟨sub, yes, len, lower⟩ := CheckCombinations.minimum c intact
    (by change roles.Nodup; decide) missing
  refine ⟨?_, fun es => (iff missing es).trans (hit_iff c).symm, ?_, sub,
    (iff _ _).mpr yes, len, fun es h => lower es ((iff _ _).mp h)⟩
  · simp only [smallest, iff]
    exact minimalLoss c intact missing
  · rw [iff]
    exact failure c missing

structure Family where
  sites : List Location
  cuts : List (List Location)
  deriving DecidableEq

def describe (c : Catalog Location Backup) : Family :=
  ⟨c.locations, roles.map (cut c)⟩

def checkProgram (r : Report) (summary : Nat × Family × Family) :=
  let before := catalog r.src []
  let after := catalog r.src r.patch
  supportedShape r.src && ready before && ready after &&
    decide (summary = (r.id, describe before, describe after))

theorem batch (a : Claim) (ws : Backup → GuardReview.Witness)
    (rs : List Report) (observed : List (Nat × Family × Family))
    (w : VerifiedTraces a ws = true) (size : rs.length = observed.length)
    (tests : (rs.zip observed).all (fun p => checkProgram p.1 p.2) = true) :
    rs.length = observed.length ∧ ∀ p ∈ rs.zip observed,
      p.2 = (p.1.id, describe (catalog p.1.src []), describe (catalog p.1.src p.1.patch)) ∧
      Certified a p.1.src [] ∧ Certified a p.1.src p.1.patch := by
  refine ⟨size, ?_⟩
  intro p h
  have yes : checkProgram p.1 p.2 = true := List.all_eq_true.mp tests p h
  simp only [checkProgram, Bool.and_eq_true, decide_eq_true_eq] at yes
  exact ⟨yes.2, verified yes.1.1.1 w yes.1.1.2, verified yes.1.1.1 w yes.1.2⟩

theorem subsets_iff {xs ys : List Location} :
    xs ∈ UniversalRepair.subsets ys ↔ xs.Sublist ys := by
  induction ys generalizing xs with
  | nil => simp [UniversalRepair.subsets]
  | cons y ys ih =>
    simp only [UniversalRepair.subsets, List.mem_append, List.mem_map, ih, List.sublist_cons_iff]
    grind

def options (c : Catalog Location Backup) (missing : List Location) :=
  (UniversalRepair.subsets missing).filter fun es =>
    es.length == (gaps c missing).length && hit c missing es

/-- The set of reported restorations is exact up to catalog order. -/
theorem options_iff (cert : Certified a src bs) :
    restored ∈ options (catalog src bs) lost ↔
    restored.Sublist lost ∧ Correct a src bs lost restored ∧
    ∀ es, Correct a src bs lost es → restored.length ≤ es.length := by
  obtain ⟨_, agrees, _, _, chosen, size, lower⟩ := cert lost
  simp only [options, List.mem_filter, subsets_iff, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨sub, cost, hitAll⟩
    exact ⟨sub, (agrees _).mpr hitAll, fun es ok => cost ▸ lower es ok⟩
  · rintro ⟨sub, ok, least⟩
    have bound := least _ chosen
    rw [size] at bound
    exact ⟨sub, Nat.le_antisymm bound (lower _ ok), (agrees _).mp ok⟩

/-- Export every tied minimum restoration for comparison with independent
store executions. Location indices refer to the checked catalog order. -/
def enumerate (c : Catalog Location Backup) : List (List Nat × Nat × List (List Nat)) :=
  let indices := fun (xs : List Location) => xs.map c.locations.idxOf
  (UniversalRepair.subsets c.locations).map fun missing =>
    let cost := (gaps c missing).length
    (indices missing, cost, (options c missing).map indices)

end CombinedReview
