import Lean.Data.Json
set_option warningAsError true

namespace Assurance.Completeness

/-- The reviewer chooses an entry point. Submitters never supply the list of obligations. -/
inductive Profile where
  | research
  | priorUse
  deriving DecidableEq

def required : Profile → List String
  | .research => ["population", "method", "patient-result", "mapping", "coverage", "review"]
  | .priorUse => ["requirements", "source", "build", "deployment", "execution",
                  "transaction", "observation"]

/-- A reference to an admitted, scoped exhibit. Authenticating the exhibit is external. -/
structure Witness where
  kind : String
  scope : String
  digest : String
  supported : Bool
  body : Lean.Json
  deriving Lean.FromJson

def isPin (s : String) : Bool :=
  s.length == 64 && s.toList.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')

def usable (scope : String) (w : Witness) : Bool :=
  w.scope == scope && isPin w.digest && w.supported

def missing (p : Profile) (scope : String) (ws : List Witness) : List String :=
  (required p).filter fun k => !(ws.any fun w => w.kind == k && usable scope w)

def complete (p : Profile) (scope : String) (ws : List Witness) : Bool :=
  isPin scope && ws.length == (required p).length &&
  decide (ws.map Witness.kind).Nodup && decide (ws.map Witness.digest).Nodup &&
  ws.all (fun w => (required p).contains w.kind && usable scope w) &&
  (missing p scope ws).isEmpty

/-- A characterization by membership and uniqueness, independent of submission order. -/
theorem complete_iff (p : Profile) (s : String) (ws : List Witness) :
    complete p s ws = true ↔
    isPin s = true ∧ ws.length = (required p).length ∧
    (ws.map Witness.kind).Nodup ∧ (ws.map Witness.digest).Nodup ∧
    (∀ w ∈ ws, w.kind ∈ required p ∧ usable s w = true) ∧
    ∀ k ∈ required p, ∃ w ∈ ws, w.kind = k ∧ usable s w = true := by
  simp [complete, missing, List.filter_eq_nil_iff, and_assoc]

theorem required_witness {p : Profile} {s : String} {ws : List Witness}
    (h : complete p s ws = true) {k : String} (hk : k ∈ required p) :
    ∃ w ∈ ws, w.kind = k ∧ w.scope = s ∧ isPin w.digest = true ∧ w.supported = true := by
  obtain ⟨w, hw, eq, ok⟩ := ((complete_iff p s ws).mp h).2.2.2.2.2 k hk
  exact ⟨w, hw, eq, by simpa [usable, and_assoc] using ok⟩

theorem omitted {p : Profile} {s : String} {ws : List Witness} {k : String}
    (hk : k ∈ required p) (absent : ∀ w ∈ ws, w.kind ≠ k) : complete p s ws = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨w, hw, eq, _⟩ := required_witness h hk
  exact absent w hw eq

theorem no_reuse {p : Profile} {s : String} {ws : List Witness}
    (h : complete p s ws = true) :
    (ws.map Witness.kind).Nodup ∧ (ws.map Witness.digest).Nodup := by
  have ok := (complete_iff p s ws).mp h
  exact ⟨ok.2.2.1, ok.2.2.2.1⟩

theorem all_usable {p : Profile} {s : String} {ws : List Witness}
    (h : complete p s ws = true) {w : Witness} (hw : w ∈ ws) :
    w.kind ∈ required p ∧ w.scope = s ∧ isPin w.digest = true ∧ w.supported = true := by
  simpa [usable, and_assoc] using ((complete_iff p s ws).mp h).2.2.2.2.1 w hw

end Assurance.Completeness
