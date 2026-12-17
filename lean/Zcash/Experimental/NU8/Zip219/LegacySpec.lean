module

public import Zcash.Experimental.NU8.Zip219.Facts
public import Zcash.Transaction.V5.Spec
public import Zcash.Transaction.V6.Spec
public import Zcash.Validation.Historical.V5ProjectionSpec
public import Zcash.Validation.Historical.V6ProjectionSpec
public import Zcash.Validation.Historical.PoolEffectsSpec

@[expose] public section

namespace Zcash.Experimental.NU8.Zip219

open Zcash.Encoding.Fields
open Zcash.Transaction

/-- The legacy coinbase definition refers to exactly one null previous output. -/
def LegacyCoinbase (inputs : List Transparent.Wire.InputView) : Prop :=
  ∃ input, inputs = [input] ∧ input.previousOutput.isNull = true

def legacyCoinbase (inputs : List Transparent.Wire.InputView) : Bool :=
  match inputs with
  | [input] => input.previousOutput.isNull
  | _ => false

def LegacyFields (version branch : Nat) (inputs : List Transparent.Wire.InputView)
    (sapling : Zcash.Pools.Sapling.WireV5.View) (f : Facts) : Prop :=
  f.version = version ∧ f.branch = branch ∧
  f.present = !(sapling.spends.isEmpty && sapling.outputs.isEmpty) ∧
  f.physical = sapling.balance.map Prod.fst ∧
  f.spends = sapling.spends.length ∧ f.outputs = sapling.outputs.length ∧
  (f.coinbase = true ↔ LegacyCoinbase inputs) ∧
  f.legacyInputs = some inputs.length

def Source5 (c : Cursor) (f : Facts) : Prop :=
  ∃ view, V5.ViewWireSpec c view { c with position := c.limit } ∧
    LegacyFields 5 view.branchId.toNat view.inputs view.sapling f

def Source6 (c : Cursor) (f : Facts) : Prop :=
  ∃ view, V6.ViewWireSpec c view { c with position := c.limit } ∧
    LegacyFields 6 view.branchId.toNat view.inputs view.sapling f

end Zcash.Experimental.NU8.Zip219
