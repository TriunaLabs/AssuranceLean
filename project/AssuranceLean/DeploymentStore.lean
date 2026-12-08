import AssuranceLean.Deployment
set_option warningAsError true
namespace Assurance.Deployment

/-- An atomic finalization stores the authenticated attempt and its optional
    durable rollout request together. Delivery may lose the response afterward. -/
structure Final where
  input : Input
  rollout : Option (String × Target)

abbrev Store := String → Option Final

def commit (s : Store) (x : Input) : Store := fun id =>
  if id = x.attempt ∧ (s id).isNone then some ⟨x, (requests x).head?⟩ else s id

def run (s : Store) (deliveries : List Input) : Store := deliveries.foldl commit s

theorem final_stable {s : Store} {id : String} {f : Final} (h : s id = some f) (later : List Input) :
    run s later id = some f := by
  induction later generalizing s with
  | nil => exact h
  | cons x xs ih =>
    apply ih
    simp [commit, h]

/-- Even a later delivery with changed authority cannot create a request for a
    finalized rejected ID. A newly authorized attempt needs its own ID. -/
theorem rejected_stays_empty (s : Store) (x : Input) (fresh : s x.attempt = none)
    (rejected : evaluate x ≠ .accept) (later : List Input) :
    run (commit s x) later x.attempt = some ⟨x, none⟩ := by
  apply final_stable
  simp [commit, fresh, requests, rejected]

def Sound (s : Store) : Prop :=
  ∀ id f, s id = some f → id = f.input.attempt ∧
    ∀ r, f.rollout = some r → covers f.input ∧ r = (id, f.input.target)

/-- A fresh authorized attempt records exactly one request in its unique slot.
    Redelivery or any other future modeled commit preserves that request. -/
theorem accepted_stays_one (s : Store) (x : Input) (fresh : s x.attempt = none)
    (accepted : evaluate x = .accept) (later : List Input) :
    run (commit s x) later x.attempt = some ⟨x, some (x.attempt, x.target)⟩ := by
  apply final_stable
  simp [commit, fresh, requests, accepted]

private theorem commit_sound (prev : Sound s) (x : Input) : Sound (commit s x) := by
  intro id f h
  unfold commit at h
  split at h
  next condition =>
    obtain ⟨rfl, _⟩ := condition
    cases h
    refine ⟨rfl, ?_⟩
    intro r created
    apply request_guard (xs := [x])
    have member : r ∈ requests x := List.mem_of_mem_head? (by exact created)
    simp [AssuranceLib.acceptedEffects, member]
  next => exact prev _ _ h

theorem reachable_sound (xs : List Input) : Sound (run (fun _ => none) xs) := by
  suffices allRuns : ∀ (s : Store), Sound s → Sound (run s xs) from
    allRuns _ (by simp [Sound])
  induction xs with
  | nil => exact fun _ h => h
  | cons x xs ih => exact fun _ h => ih _ (commit_sound h x)

end Assurance.Deployment

