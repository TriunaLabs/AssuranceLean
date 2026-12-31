import AssuranceRuntime.ContextGuard
import AssuranceRuntime.Custody
import AssuranceLean.Curriculum
import AssuranceLean.EvidenceProfiles
open Lean AssuranceRuntime.ContextGuard AssuranceRuntime.Custody Assurance.Curriculum Assurance.Profiles

def batch {α β : Type} [FromJson α] [ToJson β] (input : Json) (fn : α → β) : Except String Json := do
  let rows : Array α ← fromJson? input
  return toJson (rows.map fn)

def runQuery (mode : String) (input : Json) : Except String Json :=
  match mode with
  | "derive" => batch input (fun (p : Label × Label) => combine p.1 p.2)
  | "project" => batch input portable
  | "resume" => batch input AssuranceRuntime.ContextGuard.resume
  | "release" => batch input allow
  | "custody" => batch input protectedProfile
  | "transfer" => batch input transfer
  | "access" => batch input (fun a => (privilege a, unionTicks a.leases a.window))
  | "catalog" => batch input (fun c => Json.mkObj [
      ("teach", toJson (minima (teaches c) c.questions)),
      ("exam", toJson (minima (separates c) c.questions)),
      ("survivors", toJson (decode c c.questions))])
  | "counterexample" => batch input counterexample
  | "research" => batch input arithmetic
  | "assertion" => batch input Assurance.Research.permitted
  | "cutoff" => batch input (fun (p : (Nat × Nat) × (Nat × Nat)) =>
      Assurance.Patent.interval p.1.1 p.1.2 p.2.1 p.2.2)
  | "support" => batch input (fun (xs : List Bool) =>
      Assurance.Research.carries (xs.map fun b => if b then .support else .attribution))
  | "union" => batch input (fun (p : Nat × Nat × Nat) => feasibleUnion p.1 p.2.1 p.2.2)
  | "dossier" => batch input (fun d => Json.mkObj [
      ("single", toJson (single d)), ("timing", toJson (timing d)), ("ready", toJson (packet d))])
  | "invoice" => batch input invoice
  | "payment" => batch input Assurance.PaymentRetry.decideRetry
  | "motion" => batch input matched
  | _ => .error "unknown query"

def main : IO Unit := do
  let line ← (← IO.getStdin).getLine
  let (mode, input) ← IO.ofExcept ((Json.parse line).bind (fromJson? (α := String × Json)))
  IO.println (← IO.ofExcept (runQuery mode input)).compress
