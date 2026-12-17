module

public import Zcash.Experimental.NU8.Zip219.LegacySpec
public import Zcash.Transaction.V5.Exec
public import Zcash.Transaction.V6.Exec

@[expose] public section

namespace Zcash.Experimental.NU8.Zip219

open Zcash.Encoding.Fields
open Zcash.Transaction

def legacyFacts (version branch : Nat) (inputs : List Transparent.Wire.InputView)
    (sapling : Zcash.Pools.Sapling.WireV5.View) : Facts where
  version := version
  branch := branch
  present := !(sapling.spends.isEmpty && sapling.outputs.isEmpty)
  physical := sapling.balance.map Prod.fst
  spends := sapling.spends.length
  outputs := sapling.outputs.length
  coinbase := legacyCoinbase inputs
  legacyInputs := some inputs.length

def decode5 (c : Cursor) : Except SourceError Facts :=
  match V5.decodeExact c with
  | .error _ => .error .malformed
  | .ok view => .ok (legacyFacts 5 view.branchId.toNat view.inputs view.sapling)

def decode6 (c : Cursor) : Except SourceError Facts :=
  match V6.decodeExact c with
  | .error _ => .error .malformed
  | .ok view => .ok (legacyFacts 6 view.branchId.toNat view.inputs view.sapling)

end Zcash.Experimental.NU8.Zip219
