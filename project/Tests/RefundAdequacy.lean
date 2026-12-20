import AssuranceLean.Adequacy
import Tests.RefundRetryLaw

set_option warningAsError true
open Assurance AssuranceRuntime.Refunds AssuranceRuntime.LLMContracts.Spending

namespace RefundBenchmark

-- Each member is a universal obligation. Scenarios for observing behavior are separate.
assurance_requirement Booking for RefundGate on Unit where
  id := "booking" revision := "1" description := "Exactly the admissible bookings."
  statement := fun g _ => ∀ c l r, g c l r = .book ↔
    r.units ≠ 0 ∧ (∀ old ∈ l, old.operation ≠ r.id) ∧ r.units + total l ≤ c

assurance_requirement History for RefundGate on Unit where
  id := "history" revision := "1" description := "Preserve the cap across any continuation."
  statement := fun g _ => ∀ c (rs : List Request) l, total l ≤ c →
    total (rs.foldl (commitFor g c) l) ≤ c

assurance_requirement Competitor for RefundGate on Unit where
  id := "competitor" revision := "1" description := "Over-budget contenders cannot both book."
  statement := fun g _ => ∀ c l a (b : Request), g c l a = .book →
    c < total l + a.units + b.units → g c (commitFor g c l a) b ≠ .book

assurance_requirement Immediate for RefundGate on Unit where
  id := "immediate" revision := "1" description := "Acknowledge immediate retries."
  statement := fun g _ => ∀ c l r, g c l r = .book → g c (commitFor g c l r) r = .replay

assurance_requirement Origin for RefundGate on Unit where
  id := "origin" revision := "1" description := "Replay requires a matching row."
  statement := fun g _ => ∀ c l r, g c l r = .replay → r.entry ∈ l

assurance_requirement Persistence for RefundGate on Unit where
  id := "persistence" revision := "1" description := "Acknowledge delayed retries."
  statement := fun g _ => ∀ c l r (xs : List Request), g c l r = .book →
    g c (xs.foldl (commitFor g c) (commitFor g c l r)) r = .replay

assurance_requirement Zero for RefundGate on Unit where
  id := "zero" revision := "1" description := "Reject zero units on any ledger."
  statement := fun g _ => ∀ c l (r : Request), r.units = 0 → g c l r = .refuse

assurance_requirement_set Refunds for RefundGate on Unit where
  id := "refund" revision := "7"
  members := [Booking, History, Competitor, Immediate, Origin, Persistence, Zero]

def reference : AdequacyStudy.Candidate Refunds :=
  ⟨decideRefund, by
    intro _ rule h
    simp [Refunds] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact refund_book_iff
    · exact refund_history_within
    · exact competing_refund_cannot_book
    · exact acknowledges_booked_retry
    · exact replay_requires_booking
    · exact acknowledges_later_retry
    · exact refuses_zero_units⟩

structure Probe where
  cap : Nat
  rows : List Request
  req : Request

def valid (p : Probe) := (∀ r ∈ p.rows, r.units ≠ 0) ∧ (p.rows.map Request.id).Nodup ∧
  total (p.rows.map Request.entry) ≤ p.cap

assurance_adequacy ValidDecision of Refunds on Probe observing Decision where
  admits := valid
  observe := fun g p => g p.cap (p.rows.map Request.entry) p.req

assurance_discharge ValidDecision.Determined proof (by
  apply ValidDecision.of_reference reference ⟨⟨0, [], ⟨"A",1⟩⟩, by
    change valid _
    simp [valid, total]⟩
  intro g h p hp
  obtain ⟨pos, ids, cap⟩ := (show valid p from hp)
  obtain ⟨ledger, agrees⟩ := determined_from_empty g
    (h () Booking (by simp [Refunds])) (h () Origin (by simp [Refunds]))
    (h () Persistence (by simp [Refunds])) p.cap p.rows.reverse p.req
  rw [ledger, valid_ledger_reachable p.cap p.rows pos ids cap] at agrees
  exact agrees)

#assurance_adequacy ValidDecision

-- The same rules can determine a stronger observation after a stateful execution.
structure HistoryProbe where
  cap : Nat
  events : List Request
  req : Request

assurance_adequacy LedgerAndDecision of Refunds on HistoryProbe observing (List Reservation × Decision) where
  admits := fun _ => True
  observe := fun g p => AdequacyStudy.afterHistory []
    (fun f => commitFor f p.cap) (fun f l r => (l, f p.cap l r)) g (p.events, p.req)

assurance_discharge LedgerAndDecision.Determined proof (by
  apply LedgerAndDecision.of_reference reference ⟨⟨0, [], ⟨"A",1⟩⟩, trivial⟩
  intro g h p _
  obtain ⟨state, agrees⟩ := determined_from_empty g
    (h () Booking (by simp [Refunds])) (h () Origin (by simp [Refunds]))
    (h () Persistence (by simp [Refunds])) p.cap p.events p.req
  exact Prod.ext state agrees)

#assurance_adequacy LedgerAndDecision
end RefundBenchmark
