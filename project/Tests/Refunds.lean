import AssuranceRuntime.Refunds

namespace RefundControls
open AssuranceRuntime.Refunds AssuranceRuntime.LLMContracts.Spending

def prior := [Request.entry ⟨"earlier", 60⟩]
def a : Request := ⟨"A", 35⟩
def b : Request := ⟨"B", 25⟩

-- Both fit a stale snapshot. Combining their independent approvals exceeds the cap.
example : decideRefund 100 prior a = .book ∧ decideRefund 100 prior b = .book ∧
    100 < total (a.entry :: b.entry :: prior) := by decide

example : decideRefund 100 (post 100 prior a) b = .refuse ∧
    decideRefund 100 (post 100 prior b) a = .refuse := by decide

#print axioms refund_cap_from_capture
#print axioms competing_refund_cannot_book
end RefundControls
