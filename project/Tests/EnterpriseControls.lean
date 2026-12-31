import AssuranceLean.Rust
import AssuranceLean.Language

set_option warningAsError true
open AssuranceLib.Enterprise

run_cmd
  Lean.Elab.Command.liftTermElabM do
    for n in [``conservation, ``atomic, ``logged, ``isolated, ``fenced, ``no_reopen, ``durable,
              ``credit_order, ``one_winner, ``independent_keys, ``denominator, ``complete,
              ``selective, ``AssuranceLean.Rust.correspondence] do
      Assurance.Language.auditAxioms n

private def start : Account := ⟨.available, 3, 0, 0, 0⟩
private def claim (s : String) : Request := ⟨.commit, s, s, "worker", "worker", 2, 2, 5, 6, true, true, 2⟩
private def research := claim "research"
private def prior := claim "prior-use"

example : step start research = ⟨.uncertain, 1, 2, 1, 1⟩ := by decide
example : step start {prior with tick := 6} = start := by decide
example : [prior, prior, {prior with command := .reject}, {prior with command := .compensate},
           prior].foldl step start = ⟨.credited, 3, 0, 1, 2⟩ := by decide
example : step start {research with scope := "prior-use"} = start := by decide
#guard (score [.missing, .accepted, .rejected]).passed == 1
