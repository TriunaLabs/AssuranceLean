import AssuranceLean.Resolution
import AssuranceLean.Adequacy

set_option warningAsError true
open Assurance.Revalidation Assurance.Revalidation.Resolution
namespace ResolutionControls

run_cmd
  Lean.Elab.Command.liftTermElabM do
    for name in [``followUp_iff, ``close_iff, ``every_remedy] do
      Assurance.Language.auditAxioms name

def original : Pin := ⟨"workspace", "study", "cohort", "result", "observer", 1, "a"⟩
def added : Pin := { original with predicate := "rerun", artifact := "b" }
def other : Pin := { added with source := "independent", artifact := "c" }
def pass : Request :=
  ⟨2, 3, 15, [⟨original, 1, .support, 0, 20⟩, ⟨original, 2, .challenge, 10, 15⟩,
              ⟨added, 3, .support, 14, 19⟩], [[original]], [[added, other]], [], true⟩

#guard close pass
#guard !close { pass with approved := false }
#guard !close { pass with atTime := 14 }
#guard !close { pass with atTime := 19 }
#guard !close { pass with opened := 3, cutoff := 4 }
#guard !close { pass with cutoff := 2 }
#guard !close { pass with original := [] }
#guard !close { pass with remedy := [] }
#guard !close { pass with remedy := [[added], [other]] }
#guard !close { pass with pending := ["prerequisite"] }
#guard !close { pass with remedy := [[{ added with subject := "pooled" }]] }
#guard !close { pass with facts := ⟨other, 2, .challenge, 12, 18⟩ :: pass.facts }
#guard !close { pass with facts := ⟨added, 4, .retire, 15, 0⟩ :: pass.facts, cutoff := 4 }

end ResolutionControls
