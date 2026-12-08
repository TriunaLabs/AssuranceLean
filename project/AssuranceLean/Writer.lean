import AssuranceLean.DeploymentStore
set_option warningAsError true
namespace Assurance.Deployment

/-- The adapter consumes both fields of this decision while holding its write lock. -/
structure WritePlan where
  verdict : Verdict
  creation : Option (String × Target)

def writePlan (x : Input) : WritePlan :=
  ⟨evaluate x, (requests x).head?⟩

theorem plan_creates_iff (x : Input) :
    (writePlan x).creation = some (x.attempt, x.target) ↔ covers x := by
  by_cases h : evaluate x = .accept <;> simp [writePlan, requests, h, ← accept_iff]

theorem fresh_plan_refines_commit (s : Store) (x : Input) (fresh : s x.attempt = none) :
    commit s x x.attempt = some ⟨x, (writePlan x).creation⟩ := by
  simp [commit, fresh, writePlan]

end Assurance.Deployment

