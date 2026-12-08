import ReportComposition

set_option warningAsError true
namespace CompositionControls
open Assurance AssuranceLib.Composition Lean ReportComposition
open AssuranceRuntime.LLMContracts.Handoffs

def parent : Grant := ⟨"author", "north", "report-7", [.read, .delegate], 5, 30⟩
def child : Grant := ⟨"reviewer", "north", "report-7", [.read], 10, 24⟩
def snapshot (g : Grant) (revoked := false) : PremiseEvidence Grant ReportReader.Snapshot :=
  ⟨g, 10, 24, ⟨revoked⟩⟩

def good : Review :=
  { request := ⟨"author", 12, parent, child⟩
    parentAudit := some ⟨parent, 5, 30, ⟨true⟩⟩
    reader := ⟨"reviewer", "north", "report-7", 15, some (snapshot child)⟩
    declared := [parentEvidence, revocationEvidence] }

-- Supply a current snapshot of the exact proposed grant so scope checks do not mask authority failures.
def withChild (g : Grant) : Review :=
  { good with request.child := g, reader.snapshot := some (snapshot g) }

def dropped : Review := { good with declared := [parentEvidence] }
def wide : Review := withChild { child with actions := [.read, .write] }
def onward : Review := withChild { child with actions := [.read, .delegate] }
def longer : Review := withChild { child with expiry := 31 }

example : run good = .ok () := rfl
example : status dropped revocationEvidence = .supported := rfl
example : run dropped = .error (.premise (.omitted revocationEvidence)) := rfl
example : run wide = .error .firstStage := rfl
example : run onward = .error .secondStage := rfl
-- A composition checking only the issuer would accept this onward-delegation grant.
example : ReportIssuer.stage.run onward.request = some (onward.request.child, 12) := rfl
-- A reader-only check would open a grant whose expiry exceeds the issuer's authority.
example : (ReportReader.stage longer.reader).run (longer.request.child, 12) = some () := rfl
-- Both individual stage implementations succeed even when the deployment drops a premise.
example : ReportIssuer.stage.run dropped.request = some (child, 12) ∧
    (ReportReader.stage dropped.reader).run (child, 12) = some () := ⟨rfl, rfl⟩

-- Mutating the reader contract itself erases the requirement from the generic composer.
-- This concrete open contradicts the independently stated end-to-end policy.
private def weakenedReader : Stage (Grant × Nat) Unit ReportReader.Need :=
  { ReportReader.stage dropped.reader with required := [] }
example : compose ReportIssuer.stage weakenedReader dropped.declared (status dropped) dropped.request =
    .ok () := rfl
example : revocationEvidence ∉ dropped.declared := by decide

def cases : List (String × Review) := [
  ("valid", good),
  ("drop-snapshot", dropped),
  ("drop-parent", { good with declared := [revocationEvidence] }),
  ("missing-snapshot", { good with reader.snapshot := none }),
  ("missing-parent", { good with parentAudit := none }),
  ("expired-snapshot", { good with reader.snapshot := some { snapshot child with expiry := 15 } }),
  ("other-snapshot", { good with reader.snapshot := some (snapshot { child with tenant := "south" }) }),
  ("add-write", wide),
  ("extend-expiry", longer),
  ("onward-delegation", onward),
  ("revoked", { good with reader.snapshot := some (snapshot child true) }),
  ("wrong-reviewer", { good with reader.reviewer := "someone-else" }),
  ("early-open", { good with reader.openedAt := 11 }) ]

def premiseName : Need → String
  | .inl .authenticatedParent => ReportIssuer.authenticatedParent.name
  | .inr .revocationSnapshot => ReportReader.revocationSnapshot.name

def result (v : Review) : Json :=
  match run v with
  | .ok () => Json.mkObj [("verdict", "opened")]
  | .error .firstStage => Json.mkObj [("verdict", "issuerRefused")]
  | .error .secondStage => Json.mkObj [("verdict", "readerRefused")]
  | .error (.premise (.omitted p)) => Json.mkObj [("verdict", "omittedPremise"), ("premise", toJson (premiseName p))]
  | .error (.premise (.unsupported p reason)) =>
    Json.mkObj [("verdict", "needsReview"), ("premise", toJson (premiseName p)), ("reason", toJson reason)]

end CompositionControls

def main : IO Unit :=
  IO.println <| (Lean.Json.mkObj (CompositionControls.cases.map fun (name, v) =>
    (name, CompositionControls.result v))).compress
