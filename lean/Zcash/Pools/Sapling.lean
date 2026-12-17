module

public import Zcash.Types
public import Zcash.Pools.Sprout

@[expose] public section

namespace Zcash.Pools.Sapling

open Zcash.Types (Hash32)

structure Spend where
  anchor : Hash32
  nullifier : Hash32
  deriving DecidableEq, BEq

/-- Decoded Sapling consensus fields. Native authorization bytes remain in the original transaction. -/
structure Bundle where
  balance : Int
  spends : List Spend
  commitments : List Hash32
  deriving DecidableEq, BEq

structure HistoricalRules where
  active : Bool
  coinbaseNotes : Bool
  plaintextVersion : Nat
  deriving DecidableEq, BEq

def hasBundle (spends : List Spend) (commitments : List Hash32) : Bool :=
  !spends.isEmpty || !commitments.isEmpty

def validBalance (maxMoney balance : Int) (spends : List Spend) (commitments : List Hash32) : Bool :=
  -maxMoney ≤ balance && balance ≤ maxMoney && (!spends.isEmpty || !commitments.isEmpty || balance = 0)

end Zcash.Pools.Sapling

namespace Zcash.Validation.Historical

open Zcash.Types

structure RecoveredOutput where
  outputIndex : Nat
  recipient : ByteArray
  value : Int
  plaintextVersion : Nat
  deriving DecidableEq, BEq

end Zcash.Validation.Historical
