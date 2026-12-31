import Lean.Data.Json
set_option warningAsError true
namespace AssuranceRuntime.Custody
open Lean

structure Route where
  controls : List String
  raw : Bool
  deriving FromJson

def exposed (domain : String) (r : Route) : Bool :=
  r.raw && r.controls.all (· == domain)

structure Custody where
  complete : Bool
  domains : List String
  routes : List Route
  deriving FromJson

def protectedProfile (c : Custody) : Bool :=
  c.complete && !c.domains.isEmpty && !c.routes.isEmpty &&
  c.routes.all (fun r => !r.controls.isEmpty && r.controls.all c.domains.contains) &&
  c.domains.all (fun d => c.routes.all (fun r => !exposed d r))

theorem one_domain {c : Custody} (ok : protectedProfile c = true)
    (d : String) (hd : d ∈ c.domains) (r : Route) (hr : r ∈ c.routes) : exposed d r = false := by
  simp [protectedProfile] at ok
  exact ok.2 d hd r hr

theorem absent_coverage (c : Custody) : protectedProfile {c with complete := false} = false := by
  simp [protectedProfile]

structure Transfer where
  custody : Custody
  exactGrant : Bool
  observed : Bool
  allowed : Bool
  inferenceOnly : Bool
  size : Nat
  remaining : Nat
  copies : Nat
  deriving FromJson

def transfer (t : Transfer) : Bool :=
  protectedProfile t.custody && t.exactGrant && t.observed && t.allowed &&
  !t.inferenceOnly && decide (0 < t.size ∧ t.size ≤ t.remaining ∧ 0 < t.copies)

theorem no_inference_export (t : Transfer) : transfer {t with inferenceOnly := true} = false := by
  simp [transfer]

theorem bounded_export {t : Transfer} (h : transfer t = true) :
    t.size ≤ t.remaining ∧ t.copies > 0 ∧ t.exactGrant = true ∧ t.observed = true := by
  simp [transfer] at h
  grind

structure Interval where
  start : Nat
  stop : Nat
  deriving FromJson

def active (w : Interval) (t : Nat) := decide (w.start ≤ t ∧ t < w.stop)

def unionTicks (ws : List Interval) (window : Interval) :=
  ((List.range' window.start (window.stop - window.start)).filter fun t => ws.any (active · t))

theorem half_open (w : Interval) : active w w.stop = false := by simp [active]

theorem union_exact (ws : List Interval) (window : Interval) (t : Nat) :
    t ∈ unionTicks ws window ↔ window.start ≤ t ∧ t < window.stop ∧
      ∃ w ∈ ws, w.start ≤ t ∧ t < w.stop := by
  have mem : t ∈ List.range' window.start (window.stop - window.start) ↔
      window.start ≤ t ∧ t < window.stop := by
    rw [List.mem_range']
    constructor
    · rintro ⟨i, hi, h⟩
      simp at h
      omega
    · intro h
      exact ⟨t - window.start, by omega, by simp; omega⟩
  simp only [unionTicks, List.mem_filter, mem]
  simp [active, and_assoc]

theorem once_per_tick (ws : List Interval) (window : Interval) :
    (unionTicks ws window).Nodup := by
  exact List.Pairwise.filter _ (List.nodup_range' 1)

structure Access where
  leases : List Interval
  window : Interval
  now : Nat
  duration : Nat
  renewals : Nat
  coverage : Bool
  activated : Bool
  nativeRight : Bool
  ticket : Bool
  denied : Bool
  independent : Bool
  conflict : Bool
  deriving FromJson

def privilege (a : Access) : Bool :=
  a.coverage && a.activated && a.nativeRight && a.ticket && !a.denied && a.independent &&
  !a.conflict && (unionTicks a.leases a.window).contains a.now &&
  decide ((unionTicks a.leases a.window).length ≤ a.duration ∧ a.leases.length ≤ a.renewals)

theorem requires_current {a : Access} (ok : privilege a = true) :
    a.activated = true ∧ a.nativeRight = true ∧ a.denied = false ∧
    a.now < a.window.stop ∧ ∃ w ∈ a.leases, w.start ≤ a.now ∧ a.now < w.stop := by
  simp [privilege, union_exact] at ok
  grind

theorem no_ticket_override (a : Access) : privilege {a with denied := true} = false := by
  simp [privilege]

end AssuranceRuntime.Custody
