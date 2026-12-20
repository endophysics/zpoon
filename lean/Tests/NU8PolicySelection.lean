module

public import Zcash.Experimental.NU8.Policy.SelectionProofs

open Zcash.Experimental.NU8.Policy Zcash.Network.Historical

example : publicActivation .mainnet = .unpublished := rfl
example : publicActivation .testnet = .proposed 4726000 := rfl
example : SelectionError.unscheduled.code ≠ SelectionError.unsupported.code := by decide
example : SelectionError.before.code ≠ SelectionError.overflow.code := by decide

/-- An explicitly omitted activation cannot select even if the public draft
has metadata; no transaction version or branch can supply this missing input. -/
example (d : Deployment) (source : Zcash.Encoding.Fields.Cursor) (h : Zcash.Header.Wire.View)
    (c : Context) (omitted : d.retained.profile.consensus.activations.nu8 = none) :
    select d source h ≠ .ok c := by
  intro ok
  have selected := (select_iff _ _ _ _).mp ok
  have active := selected.2.1
  simp [omitted] at active

/-- A candidate below the configured activation cannot select NU8. -/
example (d : Deployment) (source : Zcash.Encoding.Fields.Cursor) (h : Zcash.Header.Wire.View)
    (c : Context) (start : Nat)
    (scheduled : d.retained.profile.consensus.activations.nu8 = some start)
    (before : d.retained.height + 1 < start) : select d source h ≠ .ok c := by
  intro ok
  have selected := (select_iff _ _ _ _).mp ok
  have active := selected.2.1
  simp [scheduled] at active
  omega

/-- A configured unknown successor is exclusive at its boundary. -/
example (d : Deployment) (source : Zcash.Encoding.Fields.Cursor) (h : Zcash.Header.Wire.View)
    (c : Context) (stop : d.stop = some (d.retained.height + 1)) :
    select d source h ≠ .ok c := by
  intro ok
  have selected := (select_iff _ _ _ _).mp ok
  have bound := selected.2.2.2.1
  simp [stop] at bound

/-- Nonmonotone configured schedules do not create an empty successful era. -/
example (d : Deployment) (source : Zcash.Encoding.Fields.Cursor) (h : Zcash.Header.Wire.View)
    (c : Context) (start stop : Nat)
    (activation : d.retained.profile.consensus.activations.nu8 = some start)
    (cutoff : d.stop = some stop) (bad : stop ≤ start) : select d source h ≠ .ok c := by
  intro ok
  have selected := (select_iff _ _ _ _).mp ok
  have ordered := selected.2.2.1
  simp [activation, cutoff] at ordered
  omega

example (d : Deployment) (source : Zcash.Encoding.Fields.Cursor) (h : Zcash.Header.Wire.View)
    (c : Context) (ok : select d source h = .ok c) :
    c.branch = Zcash.Network.NU8.branchId.toNat ∧ c.time = h.time.toNat := by
  have facts := selected_bindings ((select_iff _ _ _ _).mp ok)
  exact ⟨facts.2.2.2.2.2.1, facts.2.2.1⟩
