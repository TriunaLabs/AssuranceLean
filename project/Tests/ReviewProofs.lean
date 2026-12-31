import AssuranceLean.ReviewLaw
import AssuranceLean.Dependencies
import AssuranceLean.Language

set_option warningAsError true
set_option maxHeartbeats 4000000
open Lean Assurance Assurance.Countermodel Assurance.ReviewLaw

namespace ReviewProofs

-- Pin the goal independently of a particular proof strategy.
example (d : Domain α) [DecidableEq α] (q : Query α) :
    search q (enumerate d.keys) = [] ↔
    ∀ v, (∀ p ∈ q.premises, p.eval v = true) → q.conclusion.eval v = true :=
  entails_iff d q

example (b : Binding) (s : Knowledge.Snapshot) (known : List String) (k : Variant)
    (sub : k = .skipReview → s.lookup b.substitutePin = .supported) :
    Arguments.reviewReady s known (implementation b k) = (candidate k).eval (project b s known) :=
  corresponds b s known k sub

run_cmd
  Lean.Elab.Command.liftTermElabM do
    for n in [``Countermodel.refutes_iff, ``Countermodel.represented, ``Countermodel.search_iff,
              ``Countermodel.exhaustive_iff, ``Countermodel.entails_iff, ``Countermodel.minimum_iff,
              ``ReviewLaw.original_exact, ``ReviewLaw.original_safe, ``ReviewLaw.nonvacuous,
              ``ReviewLaw.corresponds, ``Arguments.ready_grounded] do
      Assurance.Language.auditAxioms n

#assurance_references [Countermodel.refutes_iff, Countermodel.represented, Countermodel.search_iff,
  Countermodel.exhaustive_iff, Countermodel.entails_iff, Countermodel.minimum_iff,
  ReviewLaw.original_exact, ReviewLaw.original_safe, ReviewLaw.nonvacuous, ReviewLaw.corresponds,
  Arguments.ready_grounded] within [Assurance.Countermodel, Assurance.ReviewLaw, Assurance.Arguments]

-- Small, separately elaborated full export for checking the reference-only format.
#assurance_dependencies [ReviewLaw.original_exact] within [Assurance.ReviewLaw.original_exact]

def report (k : Variant) : Json :=
  let rows := enumerate domain.keys
  let q := challenge k
  let examples := search q rows
  Json.mkObj [
    ("count", toJson examples.length),
    ("cases", toJson (rows.map fun v =>
      Json.mkObj [("truth", toJson (domain.keys.map v)), ("accepts", toJson (q.accepts v)),
                  ("required", toJson (q.conclusion.eval v))]))]

#eval IO.println (Json.mkObj [
  ("original", report .original), ("skipConfirmation", report .skipConfirmation),
  ("ignoreVeto", report .ignoreVeto), ("skipReview", report .skipReview)]).compress

end ReviewProofs
