import AssuranceRuntime.Authority
open AssuranceRuntime
set_option warningAsError true
private def sc : Scope := ⟨"tenant","digest","policy","state"⟩
private def target : Target := ⟨sc,"subject","worker","local"⟩
private def w : Window := ⟨2,4⟩
private def exampleInput : Input :=
  ⟨target,target,sc,"tenant","policy","state",.payment,[.charge,.audit],w,w,w,2,true,true,true,true⟩

example : plan exampleInput = some [.charge,.audit] := rfl
example : plan {exampleInput with allowed := [.charge]} = none := rfl
example : plan {exampleInput with unrevoked := false} = none := rfl
example : plan {exampleInput with evidence.state := "old"} = none := rfl
example : plan {exampleInput with activeTenant := "other"} = none := rfl
example : plan {exampleInput with now := 4} = none := rfl
example : plan {exampleInput with now := 1} = none := rfl
example : plan {exampleInput with operation := .deployment, allowed := [.rollout]} = some [.rollout] := rfl
#print axioms AssuranceRuntime.plan_iff
#print axioms AssuranceRuntime.boundary_guard

