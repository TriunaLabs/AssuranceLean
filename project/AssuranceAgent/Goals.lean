import AssuranceLib
open Assurance AssuranceLib
namespace AgentGoals

/-- Two independent writes preserve a third reader's view. -/
abbrev TwoWrites : Prop :=
  ∀ {K V : Type} [DecidableEq K] (db : K → V) (r a b : K) (x y : V),
    r ≠ a → r ≠ b → writeCell (writeCell db a x) b y r = db r

/-- State observed after the first commit equals state after any number of retries. -/
abbrev StableObservation : Prop :=
  ∀ {S : Type} (f : S → S) (s : S) (n : Nat), (∀ t, f (f t) = f t) →
    f s = (List.replicate n ()).foldl (fun acc _ => f acc) (f s)

abbrev ScopedPermit : Prop :=
  ∀ (trust : Lease → Prop) (l : Lease) (s : Scope) (t : Nat),
    Attested trust l → Applicable l s t → Authority trust l s t
abbrev MissingLease : Prop :=
  ∀ (trust : Lease → Prop) (l : Lease) (s : Scope) (t : Nat),
    Attested trust l → Authority trust l s t
abbrev OverlappingWrite : Prop :=
  ∀ (db : Nat → Nat) (k v : Nat), writeCell db k v k = db k

abbrev TenantFlags : Prop :=
  ∀ (db : Nat → Bool) (reader first second : Nat) (x y : Bool),
    reader ≠ first → reader ≠ second → writeCell (writeCell db first x) second y reader = db reader

abbrev TenantQuotas : Prop :=
  ∀ (db : String → Nat) (reader first second : String) (x y : Nat),
    reader ≠ first → reader ≠ second → writeCell (writeCell db first x) second y reader = db reader

abbrev TenantMessages : Prop :=
  ∀ (db : Nat × Nat → String) (reader first second : Nat × Nat) (x y : String),
    reader ≠ first → reader ≠ second → writeCell (writeCell db first x) second y reader = db reader

abbrev TenantCounters : Prop :=
  ∀ (db : Nat → Int) (reader first second : Nat) (x y : Int),
    reader ≠ first → reader ≠ second → writeCell (writeCell db first x) second y reader = db reader

abbrev RetryFlag : Prop :=
  ∀ (update : Bool → Bool) (s : Bool) (n : Nat), (∀ t, update (update t) = update t) →
    update s = (List.replicate n ()).foldl (fun acc _ => update acc) (update s)

abbrev RetryCount : Prop :=
  ∀ (update : Nat → Nat) (s : Nat) (n : Nat), (∀ t, update (update t) = update t) →
    update s = (List.replicate n ()).foldl (fun acc _ => update acc) (update s)

abbrev RetryMessage : Prop :=
  ∀ (update : String → String) (s : String) (n : Nat), (∀ t, update (update t) = update t) →
    update s = (List.replicate n ()).foldl (fun acc _ => update acc) (update s)

abbrev RetryPair : Prop :=
  ∀ (update : Nat × Bool → Nat × Bool) (s : Nat × Bool) (n : Nat), (∀ t, update (update t) = update t) →
    update s = (List.replicate n ()).foldl (fun acc _ => update acc) (update s)
end AgentGoals
