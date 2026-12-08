import Lean
set_option warningAsError true

namespace Assurance
universe u v w

/-- Effects are modeled as a trace, not as actual external IO. -/
structure Outcome (β : Type v) where
  value : β
  effects : List String

/-- A relational postcondition may refer to the original input. -/
structure Contract (α : Type u) (β : Type v) where
  pre : α → Prop
  post : α → Outcome β → Prop

/-- Executable implementation and a proof about that very implementation. -/
structure Verified {α : Type u} {β : Type v} (c : Contract α β) where
  run : α → Outcome β
  sound : ∀ a, c.pre a → c.post a (run a)

/-- Dependent proof-carrying output, for callers with established prerequisites. -/
def invoke {α : Type u} {β : Type v} {c : Contract α β}
    (f : Verified c) (a : α) (h : c.pre a) : {o : Outcome β // c.post a o} :=
  ⟨f.run a, f.sound a h⟩

/-- Sequential composition records both modeled effect traces. -/
def sequence {α : Type u} {β : Type v} {γ : Type w}
    (f : α → Outcome β) (g : β → Outcome γ) (a : α) : Outcome γ :=
  let b := f a
  let c := g b.value
  ⟨c.value, b.effects ++ c.effects⟩

/-- Composition is permitted only with proof of precondition compatibility
    AND proof of the chosen combined postcondition. -/
def compose {α : Type u} {β : Type v} {γ : Type w}
    {c : Contract α β} {d : Contract β γ} {e : Contract α γ}
    (f : Verified c) (g : Verified d)
    (initial : ∀ a, e.pre a → c.pre a)
    (bridge : ∀ a b, c.post a b → d.pre b.value)
    (combine : ∀ a b z, c.post a b → d.post b.value z →
      e.post a ⟨z.value, b.effects ++ z.effects⟩) : Verified e where
  run := sequence f.run g.run
  sound := by
    intro a h
    exact combine a (f.run a) (g.run (f.run a).value)
      (f.sound a (initial a h))
      (g.sound (f.run a).value (bridge a (f.run a) (f.sound a (initial a h))))

/-- Unbounded finite-trace induction; no fixed exploration depth. -/
inductive Trace {S : Type u} (step : S → S → Prop) : S → S → Prop where
  | refl (s : S) : Trace step s s
  | snoc {s t z : S} : Trace step s t → step t z → Trace step s z

theorem trace_preserves {S : Type u} {step : S → S → Prop} {P : S → Prop}
    (preserve : ∀ s t, step s t → P s → P t)
    {s t : S} (tr : Trace step s t) (initial : P s) : P t := by
  induction tr with
  | refl => exact initial
  | snoc _ edge ih => exact preserve _ _ edge ih

/-- Type-indexed authorization: the indices cannot be silently substituted. -/
structure Permit (policy : Nat → Nat → Nat → Prop)
    (tenant artifact snapshot : Nat) : Prop where
  authorized : policy tenant artifact snapshot

end Assurance
