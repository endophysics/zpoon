module

public import Zcash.Pools.Sapling
public import Zcash.Pools.Sprout.HistoricalExec

@[expose] public section

namespace Zcash.Validation.Historical

def addSaplingNullifiers (duplicate : ε) (nullifiers : HashSet) : List Zcash.Pools.Sapling.Spend → Except ε HashSet
  | [] => .ok nullifiers
  | spend :: rest => do
      if !freshNullifier nullifiers spend.nullifier then .error duplicate
      addSaplingNullifiers duplicate (nullifiers.insert spend.nullifier spend.nullifier) rest

def knownSaplingAnchors (anchors : HashSet) (spends : List Zcash.Pools.Sapling.Spend) : Bool :=
  spends.all fun spend => (anchors[spend.anchor]?).isSome

end Zcash.Validation.Historical
