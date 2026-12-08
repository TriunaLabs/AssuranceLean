import AssuranceRuntime.LLMContracts

set_option warningAsError true
namespace ContractControls
open AssuranceRuntime.LLMContracts

structure Control where
  name : String
  expected : String
  observed : String
  deriving Repr

def verdict (b : Bool) := if b then "accept" else "reject"

namespace CitationCases
open Citations
def key : Key := ⟨"team-a", "operations-guide", "rev-2", 3⟩
def earlier : Key := { key with revision := "rev-1" }
def other : Key := { key with tenant := "team-b" }
def absentPassage : Key := { key with passage := 4 }
def text := "Receipts expire after seven days."
-- The corpus contains earlier and other-tenant copies of these exact words.
-- Only the current passage and one unresolved key are in this retrieval set.
def ctx : Context := ⟨[key, absentPassage], fun k =>
  if k ∈ [key, earlier, other] then some text else none⟩
def one (k : Key) (q : String) := verdict (accept ctx [⟨k, q⟩])
def cases : List Control := [
  ⟨"authorized exact passage", "accept", one key text⟩,
  ⟨"stale revision with identical words", "reject", one earlier text⟩,
  ⟨"other tenant with identical words", "reject", one other text⟩,
  ⟨"authorized key with missing passage", "reject", one absentPassage text⟩,
  ⟨"altered quote", "reject", one key "Receipts never expire."⟩,
  ⟨"empty citations", "reject", verdict (accept ctx [])⟩,
  ⟨"mixed valid and invalid references", "reject",
    verdict (accept ctx [⟨key, text⟩, ⟨earlier, text⟩])⟩]
end CitationCases

namespace SpendingCases
open Spending
def first : Reservation := ⟨"op-1", "summarize/doc-a", 7⟩
def second : Reservation := ⟨"op-2", "translate/doc-b", 3⟩
def ledger := step 10 (step 10 [] first) second
def outcome (state : List Reservation) (r : Reservation) : String :=
  match decideRequest 10 state r with
  | .book => "book"
  | .replay => "replay"
  | .refuse => "refuse"
def cases : List Control := [
  ⟨"first booking", "book", outcome [] first⟩,
  ⟨"exact remaining budget", "book", outcome [first] second⟩,
  ⟨"retry after another booking at capacity", "replay", outcome ledger first⟩,
  ⟨"retry preserves total", "10", toString (total (step 10 ledger first))⟩,
  ⟨"over-budget new key", "refuse", outcome [first] { second with units := 4 }⟩,
  ⟨"same key changed price", "refuse", outcome [first] { first with units := 1 }⟩,
  ⟨"same key changed action", "refuse", outcome [first] { first with action := second.action }⟩,
  ⟨"refusal preserves total", "7", toString (total (step 10 [first] { second with units := 4 }))⟩]
end SpendingCases

namespace HandoffCases
open Handoffs
def parent : Grant := ⟨"planner", "team-a", "report", [.read, .delegate], 2, 10⟩
def child : Grant := ⟨"reviewer", "team-a", "report", [.read], 4, 8⟩
def middle : Grant := { child with actions := [.read, .delegate] }
def leaf : Grant := { child with holder := "auditor", start := 5, expiry := 7 }
def outcome (g : Grant) := verdict (issue "planner" 4 parent g)
def cases : List Control := [
  ⟨"narrow grant at its start", "accept", outcome child⟩,
  ⟨"two bounded handoffs", "accept", verdict (issue "planner" 4 parent middle &&
    issue "reviewer" 5 middle leaf)⟩,
  ⟨"wider action set", "reject", outcome { child with actions := [.write] }⟩,
  ⟨"wrong resource", "reject", outcome { child with resource := "archive" }⟩,
  ⟨"wrong tenant", "reject", outcome { child with tenant := "team-b" }⟩,
  ⟨"expiry extension", "reject", outcome { child with expiry := 11 }⟩,
  ⟨"backdated before parent start", "reject", outcome { child with start := 0 }⟩,
  ⟨"at exclusive expiry", "reject", verdict (issue "planner" 8 parent child)⟩,
  ⟨"wrong issuer", "reject", verdict (issue "guest" 4 parent child)⟩,
  ⟨"onward grant without delegation", "reject", verdict (issue "reviewer" 5 child leaf)⟩]
end HandoffCases

def controls := CitationCases.cases ++ SpendingCases.cases ++ HandoffCases.cases
example : controls.all (fun c => c.observed == c.expected) = true := by decide

#print axioms Citations.accept_iff
#print axioms Spending.book_iff
#print axioms Spending.history_within
#print axioms Spending.retry_stable
#print axioms Spending.booked_key_stays_used
#print axioms Handoffs.issue_iff
#print axioms Handoffs.covers_parent
#print axioms Handoffs.within_trans

end ContractControls

def main : IO Unit := do
  for c in ContractControls.controls do
    IO.println s!"{c.name} | expected={c.expected} observed={c.observed}"
    if c.observed != c.expected then throw (IO.userError c.name)
