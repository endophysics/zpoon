module

public import Zcash.Pools.Sprout

@[expose] public section

namespace Zcash.Validation.Historical

open Zcash.Types

def freshNullifier (nullifiers : HashSet) (nullifier : Hash32) : Bool :=
  (nullifiers[nullifier]?).isNone

def addSproutNullifiers (duplicate : ε) (nullifiers : HashSet) : List Zcash.Pools.Sprout.JoinSplit → Except ε HashSet
  | [] => .ok nullifiers
  | joinSplit :: rest => do
      if !freshNullifier nullifiers joinSplit.nullifiers.1 then .error duplicate
      let nullifiers := nullifiers.insert joinSplit.nullifiers.1 joinSplit.nullifiers.1
      if !freshNullifier nullifiers joinSplit.nullifiers.2 then .error duplicate
      addSproutNullifiers duplicate (nullifiers.insert joinSplit.nullifiers.2 joinSplit.nullifiers.2) rest

def sproutDelta (joinsplits : List Zcash.Pools.Sprout.JoinSplit) : Int :=
  joinsplits.foldl (init := 0) fun total joinSplit => total + joinSplit.vpubOld - joinSplit.vpubNew

end Zcash.Validation.Historical
