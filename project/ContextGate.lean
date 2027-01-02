import AssuranceRuntime.ContextGuard
import AssuranceRuntime.ContextReuse
import AssuranceRuntime.Custody
import AssuranceLean.Curriculum
import AssuranceLean.EvidenceProfiles
open Lean AssuranceRuntime.ContextGuard AssuranceRuntime.Custody Assurance.Curriculum Assurance.Profiles

def batch {α β : Type} [FromJson α] [ToJson β] (input : Json) (fn : α → β) : Except String Json := do
  let rows : Array α ← fromJson? input
  return toJson (rows.map fn)

/-- Reject malformed rows (including legacy Boolean vectors) individually.
    A missing field must not turn into a default positive or hide neighboring results. -/
def reviewBatch {α : Type} [FromJson α] (input fallback : Json) (fn : α → Json) :
    Except String Json := do
  let rows ← input.getArr?
  return .arr (rows.map fun row => match fromJson? row with
    | .ok value => fn value
    | .error _ => fallback)

def malformed : Json := Json.mkObj [
  ("ready", toJson false), ("complete", toJson false), ("corresponds", toJson false),
  ("error", toJson "invalid-evidence")]

def evidenceFields (p : Assurance.Completeness.Profile) (scope : String)
    (ws : List Assurance.Completeness.Witness) : List (String × Json) :=
  [("complete", toJson (Assurance.Completeness.complete p scope ws)),
   ("missing", toJson (Assurance.Completeness.missing p scope ws))]

def runQuery (mode : String) (input : Json) : Except String Json :=
  match mode with
  | "derive" => batch input (fun (p : Label × Label) => combine p.1 p.2)
  | "project" => batch input portable
  | "resume" => batch input AssuranceRuntime.ContextGuard.resume
  | "recover-research" => reviewBatch input (toJson "quarantined") fun
      (c, s) => toJson (AssuranceRuntime.ContextReuse.recover c
        (AssuranceRuntime.ContextReuse.study c.boundary.request s))
  | "recover-prior-use" => reviewBatch input (toJson "quarantined") fun
      (c, d) => toJson (AssuranceRuntime.ContextReuse.recover c
        (AssuranceRuntime.ContextReuse.practice c.boundary.request d))
  | "broker-research" => reviewBatch input (toJson "quarantined") fun
      (b, s) => toJson (AssuranceRuntime.ContextReuse.decideStep b
        (AssuranceRuntime.ContextReuse.study b.request s))
  | "broker-prior-use" => reviewBatch input (toJson "quarantined") fun
      (b, d) => toJson (AssuranceRuntime.ContextReuse.decideStep b
        (AssuranceRuntime.ContextReuse.practice b.request d))
  | "reuse-research" => reviewBatch input (toJson false) fun (r, s) =>
      toJson (AssuranceRuntime.ContextReuse.study r s)
  | "reuse-prior-use" => reviewBatch input (toJson false) fun (r, d) =>
      toJson (AssuranceRuntime.ContextReuse.practice r d)
  | "release" => batch input allow
  | "custody" => batch input protectedProfile
  | "transfer" => batch input transfer
  | "access" => batch input (fun a => (privilege a, unionTicks a.leases a.window))
  | "catalog" => batch input (fun c => Json.mkObj [
      ("teach", toJson (minima (teaches c) c.questions)),
      ("exam", toJson (minima (separates c) c.questions)),
      ("survivors", toJson (decode c c.questions))])
  | "counterexample" => batch input counterexample
  | "research" => reviewBatch input malformed fun (s : Assurance.Research.Submission) =>
      Json.mkObj ([("arithmetic", toJson (arithmetic s.calculation)),
        ("targetValid", toJson (Assurance.Correspondence.validStudy s.claim.target)),
        ("countsMatch", toJson (s.calculation.events == s.claim.target.events &&
                               s.calculation.total == s.claim.target.total)),
        ("corresponds", toJson (Assurance.Completeness.complete .research s.claim.citation
          s.claim.premises && Assurance.Research.consistent s)),
        ("mismatched", toJson (Assurance.Correspondence.mismatches
          (Assurance.Research.studyRule s.claim) s.claim.premises)),
        ("ready", toJson (Assurance.Research.ready s))] ++
        evidenceFields .research s.claim.citation s.claim.premises)
  | "assertion" => reviewBatch input (toJson false) (toJson ∘ Assurance.Research.permitted)
  | "cutoff" => batch input (fun (p : (Nat × Nat) × (Nat × Nat)) =>
      Assurance.Patent.interval p.1.1 p.1.2 p.2.1 p.2.2)
  | "support" => batch input (fun (xs : List Bool) =>
      Assurance.Research.carries (xs.map fun b => if b then .support else .attribution))
  | "union" => batch input (fun (p : Nat × Nat × Nat) => feasibleUnion p.1 p.2.1 p.2.2)
  | "dossier" => reviewBatch input malformed fun (d : Dossier) =>
      Json.mkObj ([("single", toJson (single d)), ("timing", toJson (timing d)),
        ("targetValid", toJson (Assurance.Correspondence.validUse d.target d.earliest d.latest)),
        ("corresponds", toJson (Assurance.Completeness.complete .priorUse d.scope d.facts &&
          consistentUse d)),
        ("mismatched", toJson (Assurance.Correspondence.mismatches (useRule d) d.facts)),
        ("ready", toJson (packet d))] ++ evidenceFields .priorUse d.scope d.facts)
  | "invoice" => batch input invoice
  | "payment" => batch input Assurance.PaymentRetry.decideRetry
  | "motion" => batch input matched
  | _ => .error "unknown query"

def main : IO Unit := do
  let line ← (← IO.getStdin).getLine
  let (mode, input) ← IO.ofExcept ((Json.parse line).bind (fromJson? (α := String × Json)))
  IO.println (← IO.ofExcept (runQuery mode input)).compress
