import AssuranceLib.Security
import AssuranceLean.Guard
set_option warningAsError true
namespace AssuranceLib

/-- Disjoint keyed transactions commute for this store. A physical adapter must also isolate
    other visible effects, including triggers and messages. -/
@[assurance_rule] theorem disjoint_commute [DecidableEq K] (db : K → V) (a b : K) (x y : V)
    (apart : a ≠ b) : writeCell (writeCell db a x) b y = writeCell (writeCell db b y) a x := by
  funext k
  by_cases ha : k = a <;> by_cases hb : k = b <;> simp_all [writeCell]

/-- Recovery may replay an idempotent transition arbitrarily many times after its first commit.
    The implementation must reuse the same logical operation and durable state. -/
@[assurance_rule] theorem replay_stable (f : S → S) (idem : ∀ s, f (f s) = f s) (s : S) (n : Nat) :
    (List.replicate n ()).foldl (fun acc _ => f acc) (f s) = f s := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ, idem] using ih

/-- A compliance report can assign a witness to every modeled emission. The policy owner
    supplies the interpretation of compliant evidence and the completeness of the observed trace. -/
@[assurance_rule] theorem witnessed_compliance {emit : C → List E} {valid : C → E → W → Prop}
    (perCall : ∀ c e, e ∈ emit c → ∃ w, valid c e w)
    (seen : (c, e) ∈ acceptedEffects emit calls) : ∃ w, valid c e w :=
  accepted_guard perCall seen
end AssuranceLib

