import AssuranceLean.Core
set_option warningAsError true

/-- A native Lean command: the macro produces an ordinary typed definition. -/
syntax "assurance_contract " ident " (" term ")" " (" term ")"
  " requires " term " ensures " term : command
macro_rules
  | `(assurance_contract $n:ident ($a:term) ($b:term) requires $p:term ensures $q:term) =>
    `(def $n : Assurance.Contract $a $b := ⟨$p, $q⟩)

/-- The proof is a Lean term; elaboration and kernel checking are native. -/
syntax "assurance_certify " ident " for " term " using " term " proof " term : command
macro_rules
  | `(assurance_certify $n:ident for $c:term using $f:term proof $p:term) =>
    `(def $n : Assurance.Verified $c := ⟨$f, $p⟩)

/-- A small domain tactic macro; it never introduces axioms or admits goals. -/
macro "assurance_step" : tactic => `(tactic| first | assumption | rfl | decide | omega)

open Lean Elab Command in
/-- A native command elaborator, not an external parser or string generator. -/
elab "assurance_theorem " n:ident " : " p:term " proof " t:term : command => do
  elabCommand (← `(theorem $n : $p := $t))
