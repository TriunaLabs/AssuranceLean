import AssuranceLean.ProofConstruction
import AssuranceLean.Evidence
set_option warningAsError true
namespace AssuranceLib

/-- Update a single tenant's cell in a total, tenant-indexed store. -/
def writeCell [DecidableEq K] (db : K → V) (k : K) (v : V) : K → V :=
  fun j => if j = k then v else db j

/-- Isolation assumes all writes pass through the indexed update and the tenant key is authentic. -/
@[assurance_rule] theorem other_tenant_unchanged [DecidableEq K] (db : K → V)
    (v : V) (distinct : reader ≠ writer) : writeCell db writer v reader = db reader := by
  simp [writeCell, distinct]

def Noninterfering (view : S → L) (observe : T → M) (f : S → T) : Prop :=
  ∀ a b, view a = view b → observe (f a) = observe (f b)

/-- Information flow composes when both components preserve the same intermediate observation.
    Callers must include every low-visible channel in their observation functions. -/
@[assurance_rule] theorem flow_compose {low : S → L} {mid : T → M} {out : U → N}
    {f : S → T} {g : T → U} (first : Noninterfering low mid f)
    (second : Noninterfering mid out g) : Noninterfering low out (g ∘ f) :=
  fun a b eq => second _ _ (first a b eq)

/-- Scoped authority requires authentic historical evidence and a currently applicable lease.
    The caller supplies the trust predicate, identity mapping and clock. -/
@[assurance_rule] theorem scoped_authority (proof : Assurance.Attested trusted lease)
    (current : Assurance.Applicable lease wanted now) : Assurance.Authority trusted lease wanted now :=
  ⟨proof, current⟩
end AssuranceLib

