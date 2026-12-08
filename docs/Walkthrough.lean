import AssuranceRuntime.Adapter
import AssuranceLean.Deployment
import AssuranceLib

namespace Walkthrough
open AssuranceRuntime AssuranceRuntime.Adapter

def key : Identity := ⟨"demo", "transfer", "attempt-1", "fixture-digest"⟩
def pay : Intent := ⟨.payment, "Alice", "Bob", 17, ""⟩
def charge := rowFor key pay .charge
def audit := rowFor key pay .audit

-- These evaluate the project's checker on three lists of observed rows.
#eval conforms key pay [charge, audit]
#eval conforms key pay [{ charge with units := 18 }, audit]
#eval conforms key pay [charge]

-- Replace 18 with 17 in the next example and run the file again.
-- The claim still says "false", so Lean will reject the proof.
example : conforms key pay [{ charge with units := 18 }, audit] = false := rfl

-- Every payment amount in this model gives equal and opposite postings.
example (units : Nat) :
    ((observe key { pay with units := units }).flatMap postings |>.map Prod.snd).sum = 0 :=
  transfer_balances key { pay with units := units }

-- Derive a reusable guarantee about any payment batch accepted by the checker.
theorem checked_payment_rows (id : Identity) (a : Intent) (rows : List Row)
    (payment : a.operation = .payment) (checked : conforms id a rows = true) :
    rows = [rowFor id a .charge, rowFor id a .audit] := by
  have exactRows : rows = observe id a := of_decide_eq_true checked
  simpa [observe, required, payment] using exactRows

-- Inspect the full premises and conclusions of the operational theorems.
#check Assurance.Payment.Workflow.execute_iff
#check AssuranceRuntime.Adapter.correspondence
#check Assurance.Deployment.accept_iff

-- The registered isolation rule can discharge this obligation for any db and v.
open AssuranceLib in
example (db : Nat → String) (writer reader : Nat) (v : String)
    (apart : reader ≠ writer) :
    writeCell db writer v reader = db reader := by assurance_search

end Walkthrough
