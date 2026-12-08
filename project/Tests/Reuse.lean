import AssuranceLib
open AssuranceLib Assurance
set_option warningAsError true
namespace Reuse

theorem authorize (historic : Attested trust l) (lease : Applicable l s now) :
    Authority trust l s now := by assurance_search

theorem isolate {k j : Nat} (db : Nat → String) (v : String) (apart : j ≠ k) :
    writeCell db k v j = db j := by assurance_search

theorem resume (f : Nat → Nat) (stable : ∀ s, f (f s) = f s) (s n : Nat) :
    (List.replicate n ()).foldl (fun acc _ => f acc) (f s) = f s := by assurance_search

example (logs : C → List E) (p : C → E → Nat → Prop)
    (per : ∀ c e, e ∈ logs c → ∃ w, p c e w) (seen : (c,e) ∈ acceptedEffects logs xs) :
    ∃ w, p c e w := witnessed_compliance per seen

open Lean Elab Command in
elab "#check_reuse" : command => do
  for (user, rule) in [(``authorize, ``scoped_authority), (``isolate, ``other_tenant_unchanged),
                       (``resume, ``replay_stable)] do
    let decl ← getConstInfo user
    unless decl.getUsedConstantsAsSet.contains rule do throwError "{user} did not use {rule}"
#check_reuse
end Reuse

