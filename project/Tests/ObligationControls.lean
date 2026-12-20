import AssuranceLean.Obligations
import AssuranceLean.Adequacy

set_option warningAsError true
open Assurance.Revalidation Assurance.Revalidation.Obligations
namespace ObligationControls

run_cmd
  Lean.Elab.Command.liftTermElabM do
    for name in [``paths_iff, ``derive_iff, ``option_iff, ``no_failure_iff] do
      Assurance.Language.auditAxioms name

def a : Pin := ⟨"w", "profile", "subject", "measured", "source", 1, "a"⟩
def b : Pin := { a with source := "alternative", artifact := "b" }
def c : Pin := { a with revision := 2, artifact := "c" }
def d : Pin := { b with revision := 2, artifact := "d" }
def raw : Node := ⟨"raw", [[a,b]], [], []⟩
def child : Node := ⟨"child", [], ["raw"], []⟩
def grand : Node := ⟨"grand", [], ["child"], []⟩
def refOnly : Node := ⟨"archive", [[b]], [], ["child"]⟩
def snap : Snapshot :=
  ⟨[raw,child,grand,refOnly], [⟨a,1,.support,0,10⟩, ⟨b,2,.support,0,20⟩,
     ⟨a,3,.challenge,9,12⟩], 3, 10, [a, { c with artifact := "a" }, { c with subject := "other" },
      { c with predicate := "wrong" }, { c with source := "other" }, c,d]⟩

#guard derive snap "grand" = [⟨⟨["grand","child","raw"], [a,b]⟩, [c,d]⟩]
#guard derive snap "archive" = []
#guard derive { snap with catalog := [] } "raw" = [⟨⟨["raw"],[a,b]⟩, []⟩]
#guard derive { snap with cutoff := 2 } "grand" = []
#guard derive { snap with atTime := 12 } "grand" = []
#guard derive { snap with atTime := 20 } "raw" = [⟨⟨["raw"],[a,b]⟩, [c,d]⟩]
#guard derive { snap with graph := [raw,child,grand,{refOnly with parents := ["child"]}] }
  "archive" = [⟨⟨["archive","child","raw"], [a,b]⟩, [c,d]⟩]

end ObligationControls
