import AssuranceLean.SemanticTransfer

set_option warningAsError true

namespace Assurance.UniversalTransfer

variable {S T I O : Type}

/-- Include intermediate observations and replies. Equal final states alone
would hide an erroneous approval followed by an immediate withdrawal. -/
def trace (step : S → I → O × S) (s : S) : List I → List O
  | [] => []
  | i :: rest => let (o, next) := step s i; o :: trace step next rest

def Equivalent (left : S → I → O × S) (right : T → I → O × T) (s : S) (t : T) :=
  ∀ inputs, trace left s inputs = trace right t inputs

/-- A forward simulation suffices for total deterministic transitions.
Model rejected calls as explicit replies on both sides. -/
theorem of_simulation (left : S → I → O × S) (right : T → I → O × T)
    (rel : S → T → Prop)
    (step : ∀ s t, rel s t → ∀ i, (left s i).1 = (right t i).1 ∧
      rel (left s i).2 (right t i).2)
    {s : S} {t : T} (start : rel s t) : Equivalent left right s t := by
  intro inputs
  induction inputs generalizing s t with
  | nil => rfl
  | cons i rest ih =>
    obtain ⟨out, next⟩ := step s t start i
    change (left s i).1 :: trace left (left s i).2 rest =
      (right t i).1 :: trace right (right t i).2 rest
    rw [out, ih next]

theorem separated {left : S → I → O × S} {right : T → I → O × T}
    {s : S} {t : T} {xs : List I} (h : trace left s xs ≠ trace right t xs) :
    ¬ Equivalent left right s t := fun eq => h (eq xs)

end Assurance.UniversalTransfer
