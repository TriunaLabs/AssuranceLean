import AssuranceLean.MinimumEvidence
import AssuranceLean.Adequacy

set_option warningAsError true
open Assurance.Revalidation Assurance.Revalidation.MinimumEvidence
namespace MinimumEvidenceControls

run_cmd
  Lean.Elab.Command.liftTermElabM do
    for name in [``mem_subsets, ``mem_minima, ``none_iff] do
      Assurance.Language.auditAxioms name

def a : Pin := ⟨"workspace", "study", "cohort", "result", "x", 1, "a"⟩
def b : Pin := { a with source := "y", artifact := "b" }
def c : Pin := { a with source := "z", artifact := "c" }
def target : Goal := ⟨"goal", [], 0, [[a, b]], [[b, c]]⟩
def shared : Problem := ⟨0, 10, [], [target]⟩

-- {a,c} is sufficient and inclusion-minimal. Only {b} has minimum cardinality.
#guard sufficient shared [a,c]
#guard !sufficient shared [a]
#guard !sufficient shared [c]
#guard solve shared = [[b]]
#guard solve { shared with goals := [{ target with remedy := [[a,b]] }] } = [[b],[a]]
#guard solve { shared with goals := [{ target with needs := ["unknown"] }] } = []
#guard solve { shared with goals := [] } = []
#guard solve { shared with goals := [{ target with remedy := [] }] } = []
#guard solve { shared with facts := [⟨b, 1, .support, 1, 11⟩], cutoff := 1 } = [[]]
#guard solve { shared with facts := [⟨b, 1, .support, 1, 10⟩], cutoff := 1 } = [[a,c]]
#guard solve { shared with facts := [⟨a, 1, .challenge, 9, 11⟩], cutoff := 1 } = []

end MinimumEvidenceControls
