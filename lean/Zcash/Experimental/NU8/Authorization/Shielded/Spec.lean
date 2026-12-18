module

public import Zcash.Experimental.NU8.Coins.Types

@[expose] public section

namespace Zcash.Experimental.NU8.Authorization.Shielded
open Zcash.Transaction.V7.Shielded
open Zcash.Transaction.Digest.V7 (Joined)

/-- One required proof owner, even for an output-only or zero-delta bundle. -/
inductive Required where
  | sapling (source : Owned Sapling.View)
  | protocol (pool : Pool) (source : Owned Protocol.View)
  deriving DecidableEq

def required (v : Joined) : List Required :=
  v.shielded.sapling.toList.map Required.sapling ++
  v.shielded.orchard.toList.map (Required.protocol .orchard) ++
  v.shielded.ironwood.toList.map (Required.protocol .ironwood)

def Required.Counts : Required → Prop
  | .sapling x => x.body.effects.spends.length < 65536 ∧ x.body.effects.outputs.length < 65536
  | .protocol _ x => x.body.effects.actions.length < 65536

instance (t : Required) : Decidable t.Counts := by cases t <;> unfold Required.Counts <;> infer_instance

/-- ZIP 219 and direction checks are also part of Coins.EconomicReadback.
ZIP 258 excludes Orchard, not just Orchard spends, from coinbase. -/
def CoinbaseAllowed (v : Joined) : Prop :=
  Fees.isCB7 v.envelope = true → v.shielded.sapling = none ∧ v.shielded.orchard = none ∧
    Fees.noSpends v.shielded.ironwood ∧ Coins.modernInputs v = []

instance (v) : Decidable (CoinbaseAllowed v) := by unfold CoinbaseAllowed; infer_instance

end Zcash.Experimental.NU8.Authorization.Shielded
