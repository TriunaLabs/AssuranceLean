import AssuranceRuntime.Adapter
open AssuranceRuntime AssuranceRuntime.Adapter
set_option warningAsError true
private def key : Identity := ⟨"tenant","subject","attempt","digest"⟩
private def pay : Intent := ⟨.payment,"Alice","Bob",17,""⟩
private def site : Intent := ⟨.deployment,"","",0,"hello"⟩

example : conforms key pay [rowFor key pay .charge, rowFor key pay .audit] = true := rfl
example : conforms key pay [rowFor key pay .audit, rowFor key pay .charge] = false := rfl
example : conforms key pay [rowFor key pay .charge] = false := rfl
example : conforms key pay [rowFor key pay .charge, rowFor key pay .charge, rowFor key pay .audit] = false := rfl
example : conforms key site [rowFor key {site with body := "stale"} .rollout] = false := rfl
example : conforms key site [rowFor {key with subject := "other"} site .rollout] = false := rfl
example : conforms key site [rowFor {key with artifact := "other"} site .rollout] = false := rfl
#print axioms AssuranceRuntime.Adapter.correspondence
#print axioms AssuranceRuntime.Adapter.transfer_balances
