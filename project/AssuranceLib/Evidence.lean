import AssuranceLean.ProofConstruction
set_option warningAsError true
namespace AssuranceLib

/-- The evaluator can read only the declared dependency values, in declaration order. -/
def fromEvidence (needed : List K) (lookup : K → V) (check : List V → R) : R :=
  check (needed.map lookup)

/-- Reuse a result across evidence changes if the evaluator reads only its declared
    dependencies and every value on that list agrees. Include clocks and policies when read. -/
@[assurance_rule] theorem unaffected_evidence {needed : List K} {before after : K → V}
    (check : List V → R) (same : ∀ k ∈ needed, before k = after k) :
    fromEvidence needed before check = fromEvidence needed after check := by
  unfold fromEvidence
  exact congrArg check (List.map_congr_left same)
end AssuranceLib

