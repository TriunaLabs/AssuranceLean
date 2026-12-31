import AssuranceLean.Countermodel

set_option warningAsError true
namespace Assurance.ReviewLaw
open Countermodel Arguments Knowledge Revalidation

inductive Input where
  | context | direct | backup | confirmation | review | veto
  deriving DecidableEq, Repr

open Input
def domain : Domain Input where
  keys := [context, direct, backup, confirmation, review, veto]
  distinct := by decide
  exhaustive := by intro k; cases k <;> decide

inductive Variant where
  | original | skipConfirmation | ignoreVeto | skipReview
  deriving DecidableEq, Repr

def required : Formula Input :=
  .conj (.atom context) (.conj (.neg (.atom veto))
    (.conj (.atom review) (.disj (.atom direct) (.conj (.atom backup) (.atom confirmation)))))

def candidate (k : Variant) : Formula Input :=
  let fallback := if k = .skipConfirmation then Formula.atom backup
    else Formula.conj (.atom backup) (.atom confirmation)
  let routes := Formula.disj (.atom direct) fallback
  let checked := if k = .skipReview then routes else Formula.conj (.atom review) routes
  .conj (.atom context) (if k = .ignoreVeto then checked else .conj (.neg (.atom veto)) checked)

/-- An unsafe approval satisfies the implementation premise and falsifies the protected target. -/
def challenge (k : Variant) : Query Input := ⟨[candidate k], required⟩

theorem original_exact (v : Model Input) :
    (candidate .original).eval v = required.eval v := by rfl

theorem original_safe : search (challenge .original) (enumerate domain.keys) = [] := by
  apply (entails_iff ..).mpr
  intro v hv
  exact hv _ (List.mem_cons_self ..)

theorem nonvacuous (k : Variant) :
    ∃ v, (challenge k).accepts v = true ∧ required.eval v = true := by
  refine ⟨fun a => decide (a = context ∨ a = direct ∨ a = review), ?_⟩
  cases k <;> decide

/-- Scope and clock are supplied by the existing signed journal. -/
structure Binding where
  target : String
  parent : String
  primaryPin : Pin
  backupPin : Pin
  confirmationPin : Pin
  guardPin : Pin
  adversePin : Pin
  mappingPin : Pin
  coveragePin : Pin
  reviewPin : Pin
  substitutePin : Pin

def implementation (b : Binding) (k : Variant) : Claim where
  name := b.target
  arguments := [
    ⟨"direct", [b.primaryPin], [b.parent], []⟩,
    ⟨"independent", if k = .skipConfirmation then [b.backupPin] else [b.backupPin, b.confirmationPin],
      [b.parent], []⟩,
    ⟨"limited", [b.backupPin], [b.parent], [b.guardPin]⟩]
  defeaters := if k = .ignoreVeto then [] else [b.adversePin]
  mapping := b.mappingPin
  coverage := b.coveragePin
  review := if k = .skipReview then b.substitutePin else b.reviewPin

def project (b : Binding) (s : Snapshot) (known : List String) : Model Input
  | context => current s [b.mappingPin, b.coveragePin] && decide (b.parent ∈ known)
  | direct => s.lookup b.primaryPin == .supported
  | backup => s.lookup b.backupPin == .supported
  | confirmation => s.lookup b.confirmationPin == .supported
  | review => s.lookup b.reviewPin == .supported
  | Input.veto => adverse s b.adversePin

/-- Symbolic bridge to the native predicate for arbitrary journal snapshots and parent results.
    The skip-review mutation substitutes a permanently positive pin. -/
theorem corresponds (b : Binding) (s : Snapshot) (known : List String) (k : Variant)
    (sub : k = .skipReview → s.lookup b.substitutePin = .supported) :
    reviewReady s known (implementation b k) = (candidate k).eval (project b s known) := by
  apply Bool.eq_iff_iff.mpr
  cases k <;> simp [implementation, reviewReady, supported, clear, fires, fits,
    candidate, Formula.eval, project] at * <;> grind

end Assurance.ReviewLaw
