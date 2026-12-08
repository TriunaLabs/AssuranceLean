import AssuranceLean
set_option warningAsError true
open Assurance.Deployment

private def target : Target := ⟨"release-bot", "deploy", "production", "A"⟩
private def sample : Input := ⟨"attempt", target, 10, ⟨target, 10, 20⟩, "A", true, "ci", "ci", "release"⟩

example : evaluate sample = .accept := rfl
example : evaluate {sample with time := 9} = .tooEarly := rfl
example : evaluate {sample with time := 20} = .expired := rfl
example : evaluate {sample with testedDigest := "B"} = .wrongDigest := rfl
example : evaluate {sample with testsPassed := false} = .testsFailed := rfl
example : evaluate {sample with ciSigner := "other"} = .wrongCI := rfl
example : evaluate {sample with suite := "lint"} = .wrongCI := rfl
example : evaluate {sample with target.action := "read", grant.scope.action := "read"} = .wrongAction := rfl
example : evaluate {sample with grant.scope.worker := "other"} = .wrongScope := rfl
example : evaluate {sample with grant.scope.action := "read"} = .wrongScope := rfl
example : evaluate {sample with grant.scope.environment := "test"} = .wrongScope := rfl
example : evaluate {sample with grant.scope.digest := "B"} = .wrongScope := rfl
-- The same final ID remains empty even after redelivery with valid authority.
example : ((run (fun _ => none) [{sample with time := 20}, sample] sample.attempt).bind
    Final.rollout).isNone = true := rfl

