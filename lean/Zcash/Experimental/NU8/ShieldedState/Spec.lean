module

public import Zcash.Experimental.NU8.ShieldedState.EventSpec
public import Zcash.Experimental.NU8.Block.Spec
public import Zcash.Validation.Historical.HistorySpec

@[expose] public section

namespace Zcash.Experimental.NU8.ShieldedState
open Zcash.Types Zcash.Validation.Historical

/-- The PQ extension has no corresponding historical field. Keep *all* legacy
coordinates, including origin metadata, when comparing with the retained index. -/
def legacyUtxos (parent : Coins.Parent) : UtxoTable :=
  .ofList (parent.entries.filterMap fun (k,c) => match c.payload with
    | .legacy o => some (k, Utxo.mk c.point ⟨o.value, o.scriptPubKey⟩ c.created c.coinbase c.version)
    | .pq _ => none)

/-- Agreement at a supplied cut, not ancestry. In particular there is no
historical FDLDF field to compare. The actual resolver must still check entry
uniqueness, the selected deployment, extension amounts and funding. -/
def ParentAgreement (ctx : Block.Context) (s : State) (parent : Coins.Parent) : Prop :=
  let e := parent.economics
  let b := e.balances.physical
  e.cut = ctx.cut ∧ Fees.Selected s.profile ctx.cut ∧ ctx.cut.parent = s.height ∧
  ctx.cut.height = s.height + 1 ∧ ctx.cut.parentId = s.tip.toWireBytes ∧
  s.history.map (·.root) = some ctx.history ∧
  s.sapling.active = true ∧ s.orchard.active = true ∧ s.ironwood.active = true ∧
  b.transparent = s.transparentValueBalance ∧ b.sprout = s.sprout.valueBalance ∧
  b.sapling = s.sapling.valueBalance ∧ b.orchard = s.orchard.valueBalance ∧
  b.ironwood = s.ironwood.valueBalance ∧ e.balances.deferred = s.deferredValueBalance ∧
  e.reserve = s.logicalNsmValueBalance ∧ (legacyUtxos parent).toList = s.utxos.toList

instance (ctx s parent) : Decidable (ParentAgreement ctx s parent) := by
  unfold ParentAgreement; dsimp only; infer_instance

/-- ZIP 258: no Orchard coinbase bundle, including one with zero balance.
Ironwood does not inherit the Orchard turnstile. -/
def OrchardRule (r : Events) : Prop :=
  0 ≤ r.balance .orchard ∧ (r.coinbase = true → r.orchard = none)

instance (r) : Decidable (OrchardRule r) := by unfold OrchardRule; infer_instance

/-- The history consumer takes fields, not a purported accepted state. -/
def roots (pools : Triple NotePoolState) : CheckedHistory.PoolRoots :=
  ⟨pools.sapling.current.root, pools.orchard.current.root, pools.ironwood.current.root⟩

/-- A frame for inspecting the proposed slices only. No commitment, prefix,
transparent or other accounting coordinate is advanced. -/
def preview (s : State) (pools : Triple NotePoolState) : State :=
  {s with sapling := pools.sapling, orchard := pools.orchard, ironwood := pools.ironwood}

end Zcash.Experimental.NU8.ShieldedState
