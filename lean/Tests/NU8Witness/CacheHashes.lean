module
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Fold
import all Init.Data.String.Defs
import all Zcash.Commitments.History.NodeSpec

public import Tests.NU8Witness.CacheData
public import Zcash.Primitives.Blake2b256.Proofs

@[expose] public section

namespace Tests.NU8Witness
open Zcash.Commitments.History Zcash.Primitives Zcash.Experimental.NU8.Acceptance

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

private theorem concreteHistory : Blake2b256.Model.hash = Blake2b256.hash :=
  funext fun p => funext fun msg => (Blake2b256.hash_eq_model p msg).symm

theorem oldHash : historyDigest Blake2b256.Model.hash oldEpoch (sourceBytes .v3 oldLeaf) =
    cache498.root := by
  rw [concreteHistory]
  decide +kernel

theorem firstHash : historyDigest Blake2b256.Model.hash History.epoch (sourceBytes .v3 firstLeaf) =
    cache499.root := by
  rw [concreteHistory]
  decide +kernel

end Tests.NU8Witness
