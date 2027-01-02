import AssuranceLean.Completeness
set_option warningAsError true

namespace Assurance.Correspondence
open Lean Completeness

/-- Canonical JSON of the exact structured statement required for a role.
    None means the role has no interpretation in this profile. -/
abbrev Rule := String → Option String

def statement (role subject : String) (fields : List (String × Json)) : Option String :=
  some (Json.mkObj (("role", toJson role) :: ("subject", toJson subject) :: fields)).compress

def matchesRole (rule : Rule) (w : Witness) :=
  decide (rule w.kind = some w.body.compress)

def mismatches (rule : Rule) (ws : List Witness) :=
  (ws.filter fun w => !matchesRole rule w).map Witness.kind

def agrees (rule : Rule) (ws : List Witness) := ws.all (matchesRole rule)

theorem agrees_iff (rule : Rule) (ws : List Witness) :
    agrees rule ws = true ↔ ∀ w ∈ ws, rule w.kind = some w.body.compress := by
  simp [agrees, matchesRole]

theorem reject_mismatch {rule : Rule} {ws : List Witness} {w : Witness}
    (mem : w ∈ ws) (bad : rule w.kind ≠ some w.body.compress) :
    agrees rule ws = false ∧ w.kind ∈ mismatches rule ws := by
  constructor
  · exact Bool.eq_false_iff.mpr fun h => bad ((agrees_iff ..).mp h w mem)
  · apply List.mem_map.mpr
    exact ⟨w, by simp [mem, matchesRole, bad], rfl⟩

theorem supported_role {p : Profile} {s k : String} {rule : Rule} {ws : List Witness}
    (all : complete p s ws = true) (ok : agrees rule ws = true) (hk : k ∈ required p) :
    ∃ w ∈ ws, w.kind = k ∧ w.scope = s ∧ w.supported = true ∧ rule k = some w.body.compress := by
  obtain ⟨w, hw, rfl, scope, _, supported⟩ := required_witness all hk
  exact ⟨w, hw, rfl, scope, supported, (agrees_iff ..).mp ok w hw⟩

def named (s : String) : Bool := !s.trimAscii.isEmpty

structure StudyTarget where
  work : String
  revision : Nat
  source : String
  locator : String
  run : String
  method : String
  events : Nat
  total : Nat
  deriving FromJson

def validStudy (t : StudyTarget) :=
  [t.work, t.locator, t.run, t.method].all named && isPin t.source &&
  decide (0 < t.revision ∧ 0 < t.total ∧ t.events ≤ t.total)

def study (t : StudyTarget) (subject cohort citation : String) (policy : Option Nat) : Rule :=
  fun role =>
    let record := statement role subject
    let run := ("run", toJson t.run)
    let group := ("cohort", toJson cohort)
    let count := ("total", toJson t.total)
    let method := ("method", toJson t.method)
    let target := ("citation", toJson citation)
    match role with
    | "population" => record [run, group, count]
    | "method" => record [run, method, ("unit", toJson "percent")]
    | "patient-result" => record [run, group, method, count, ("events", toJson t.events)]
    | "mapping" => record [target, ("work", toJson t.work), ("revision", toJson t.revision),
                          ("source", toJson t.source), ("locator", toJson t.locator)]
    | "coverage" => record [run, group, count, ("observed", toJson t.total)]
    | "review" => record [target, ("policy", toJson policy), ("approved", toJson true)]
    | _ => none

structure UseTarget where
  subject : String
  operation : String
  source : String
  build : String
  site : String
  configuration : String
  transaction : String
  tick : Nat
  effect : String
  observer : String
  deriving FromJson

def validUse (t : UseTarget) (start stop : Nat) :=
  [t.subject, t.operation, t.site, t.configuration, t.transaction, t.effect, t.observer].all named &&
  isPin t.source && isPin t.build && t.observer.trimAscii.toString != t.subject.trimAscii.toString &&
  decide (start ≤ t.tick ∧ t.tick ≤ stop)

def practice (t : UseTarget) (limitations : List String) : Rule :=
  fun role =>
    let record := statement role t.subject
    let op := ("operation", toJson t.operation)
    let source := ("source", toJson t.source)
    let build := ("build", toJson t.build)
    let site := ("site", toJson t.site)
    let config := ("configuration", toJson t.configuration)
    let tx := ("transaction", toJson t.transaction)
    let tick := ("tick", toJson t.tick)
    let effect := ("effect", toJson t.effect)
    match role with
    | "requirements" => record [op, ("limitations", toJson limitations)]
    | "source" => record [op, source]
    | "build" => record [source, build]
    | "deployment" => record [build, site, config]
    | "execution" => record [op, site, config, build, tx, tick, effect]
    | "transaction" => record [op, tx, tick, ("commercial", toJson true)]
    | "observation" => record [op, site, build, tx, tick, effect, ("observer", toJson t.observer)]
    | _ => none

end Assurance.Correspondence
