import AssuranceLean.ProofConstruction
set_option warningAsError true
namespace AssuranceLib
open Assurance

/-- Specification refinement requires the new precondition to imply the implementation's
    precondition and explicit translations for its result and effect guarantees. -/
@[assurance_rule] theorem refine_skill {c d : SkillContract I O E} {run : I → O × List E}
    (impl : Implements c run) (pre : ∀ i, d.ready i → c.ready i)
    (post : ∀ i o, d.ready i → c.ensures i o → d.ensures i o)
    (eff : ∀ i e, d.ready i → c.permits i e → d.permits i e) : Implements d run := by
  constructor
  · intro i h; exact post i _ h (impl.guarantee i (pre i h))
  · intro i h e mem; exact eff i e h (impl.effects i (pre i h) e mem)

def chain (f : I → M × List E) (g : M → O × List E) (i : I) : O × List E :=
  let a := f i
  let b := g a.1
  (b.1, a.2 ++ b.2)

/-- Sequential skills preserve the composed contract if the first result enables the second
    and the caller supplies joint postcondition and effect coverage for both stages. -/
@[assurance_rule] theorem chain_skills {a : SkillContract I M E} {b : SkillContract M O E}
    {c : SkillContract I O E} (hf : Implements a f) (hg : Implements b g)
    (pre : ∀ i, c.ready i → a.ready i)
    (next : ∀ i m, c.ready i → a.ensures i m → b.ready m)
    (post : ∀ i m o, c.ready i → a.ensures i m → b.ensures m o → c.ensures i o)
    (left : ∀ i e, c.ready i → a.permits i e → c.permits i e)
    (right : ∀ i m e, c.ready i → a.ensures i m → b.permits m e → c.permits i e) :
    Implements c (chain f g) := by
  constructor
  · intro i h
    have ha := hf.guarantee i (pre i h)
    exact post _ _ _ h ha (hg.guarantee _ (next _ _ h ha))
  · intro i h e member
    have ha := hf.guarantee i (pre i h)
    rcases List.mem_append.mp member with l | r
    · exact left _ _ h (hf.effects _ (pre i h) _ l)
    · exact right _ _ _ h ha (hg.effects _ (next _ _ h ha) _ r)

/-- A positive decision implies both independent requirements when each boolean checker
    is sound for its own predicate. Completeness needs separate hypotheses. -/
@[assurance_rule] theorem decision_requires_both {a b : Bool} {p q : Prop}
    (ha : a = true → p) (hb : b = true → q) (accepted : (a && b) = true) : p ∧ q := by
  obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp accepted
  exact ⟨ha x, hb y⟩
end AssuranceLib

