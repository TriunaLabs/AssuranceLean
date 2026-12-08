set_option warningAsError true

namespace AssuranceLib

/-- Keep each emitted effect paired with the context of its own invocation. -/
def acceptedEffects (emit : C → List E) (contexts : List C) : List (C × E) :=
  contexts.flatMap fun c => (emit c).map fun e => (c, e)

/-- A workflow discharges a local soundness obligation for its actual emitter.
    Any sequence of invocations then preserves the guard at each emission. -/
theorem accepted_guard {emit : C → List E} {guard : C → E → Prop}
    (localSound : ∀ c e, e ∈ emit c → guard c e)
    {contexts : List C} {c : C} {e : E}
    (seen : (c, e) ∈ acceptedEffects emit contexts) : guard c e := by
  rcases List.mem_flatMap.mp seen with ⟨ctx, _, mapped⟩
  rcases List.mem_map.mp mapped with ⟨effect, occurred, eq⟩
  cases eq
  exact localSound _ _ occurred

end AssuranceLib

