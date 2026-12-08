import AssuranceLean.ExternalPremise

set_option warningAsError true
namespace AssuranceLib.Composition
open Assurance

/-- An accepted result exactly meets the stage specification. Each author owns its premise type. -/
structure Stage (I O P : Type) where
  required : List P
  run : I → Option O
  spec : I → O → Prop
  correct : ∀ i o, run i = some o ↔ spec i o

inductive Problem (P : Type) where
  | omitted (premise : P)
  | unsupported (premise : P) (reason : PremiseStatus)
  deriving DecidableEq

def firstProblem [DecidableEq P] (declared : List P) (status : P → PremiseStatus) :
    List P → Option (Problem P)
  | [] => none
  | p :: ps =>
    if p ∉ declared then some (.omitted p)
    else if status p ≠ .supported then some (.unsupported p (status p))
    else firstProblem declared status ps

theorem firstProblem_none_iff [DecidableEq P] (declared : List P) (status : P → PremiseStatus)
    (ps : List P) : firstProblem declared status ps = none ↔
    ∀ p ∈ ps, p ∈ declared ∧ status p = .supported := by
  induction ps with
  | nil => simp [firstProblem]
  | cons p ps ih =>
    by_cases listed : p ∈ declared <;> by_cases ok : status p = .supported <;>
      simp [firstProblem, listed, ok, ih]

inductive Refusal (P : Type) where
  | premise (problem : Problem P)
  | firstStage | secondStage
  deriving DecidableEq

def required (a : Stage I M P) (b : Stage M O Q) : List (Sum P Q) :=
  a.required.map Sum.inl ++ b.required.map Sum.inr

def compose [DecidableEq P] [DecidableEq Q] (a : Stage I M P) (b : Stage M O Q)
    (declared : List (Sum P Q)) (status : Sum P Q → PremiseStatus) (i : I) :
    Except (Refusal (Sum P Q)) O :=
  match firstProblem declared status (required a b) with
  | some reason => .error (.premise reason)
  | none =>
    match a.run i with
    | none => .error .firstStage
    | some m =>
      match b.run m with
      | none => .error .secondStage
      | some o => .ok o

theorem compose_ok_iff [DecidableEq P] [DecidableEq Q] (a : Stage I M P) (b : Stage M O Q)
    (declared : List (Sum P Q)) (status : Sum P Q → PremiseStatus) (i : I) (o : O) :
    compose a b declared status i = .ok o ↔
      (∀ p ∈ required a b, p ∈ declared ∧ status p = .supported) ∧
      ∃ m, a.spec i m ∧ b.spec m o := by
  simp only [← firstProblem_none_iff, ← a.correct, ← b.correct]
  cases hp : firstProblem declared status (required a b) with
  | some problem => simp [compose, hp]
  | none =>
    cases ha : a.run i with
    | none => simp [compose, hp, ha]
    | some m => cases hb : b.run m <;> simp [compose, hp, ha, hb]

end AssuranceLib.Composition
