import AssuranceLean.Selective
import AssuranceLean.Language

set_option warningAsError true
open Assurance.Selective

run_cmd
  Lean.Elab.Command.liftTermElabM do
    for n in [``route_stable, ``local_stable, ``rounds, ``preserve, ``incremental_eq_full,
              ``retained_parents, ``selective_replay, ``fence, ``pending_range] do
      Assurance.Language.auditAxioms n

private def fresh : Lease := ⟨8, 3, 2, "head"⟩

#guard publish fresh fresh 19 20 == 4
#guard publish fresh fresh 20 20 == 3
#guard publish {fresh with generation := 7} fresh 19 20 == 3
#guard publish {fresh with attempt := 1} fresh 19 20 == 3
#guard publish {fresh with head := "old"} fresh 19 20 == 3
#guard publish {fresh with cursor := 2} fresh 19 20 == 3
