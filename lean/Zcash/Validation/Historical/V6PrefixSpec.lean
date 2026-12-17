module

public import Zcash.Validation.Historical.V5PrefixSpec
public import Zcash.Validation.Historical.V6ComputedProjectionSpec

@[expose] public section

namespace Zcash.Validation.Historical.V6SignatureDigest

open Zcash.Encoding.Fields (Cursor)
open Zcash.Transaction
open Zcash.Types (OutPoint)

abbrev LegacyHash := V5SignatureDigest.LegacyHash
abbrev V6Hash := Zcash.Primitives.Blake2b256.Interpretation
abbrev LegacyPredecessor := V5SignatureDigest.LegacyPredecessor

/-- One predecessor paired by ordinal with its original transaction.  V1 through
V5 retain their existing source relations; V6 adds the independently computed
TxID and authorization commitment over its restricted original occurrence. -/
structure OriginalPredecessor (sha : LegacyHash) (hash : V6Hash) (raw : ByteArray)
    (blockView : Zcash.Block.Supported.View) (block : Zcash.Primitives.Historical.Block)
    (index : Nat) (view : Supported.View) (tx : Transaction) : Prop where
  wireAt : blockView.transactions[index]? = some view
  dtoAt : block.transactions[index]? = some tx
  backing : view.cursor.bytes = raw
  projection : LegacyPredecessor sha view tx ∨
    (∃ v5, view = .v5 v5 ∧ V5ComputedProjection.BlockComputed hash raw blockView index v5 tx) ∨
      ∃ original v6, view = .v6 original ∧
        V6ComputedProjection.BlockComputed hash raw blockView index original v6 tx
  outputs : tx.outputs = view.outputs.map (fun out => ⟨out.value, out.scriptPubKey.extract raw⟩)

/-- Only indices strictly before the chosen transaction are predecessors.  This
checker authenticates neither the supplied header DTO nor an unselected suffix. -/
structure OriginalPrefix (sha : LegacyHash) (hash : V6Hash) (raw : ByteArray)
    (blockView : Zcash.Block.Supported.View) (block : Zcash.Primitives.Historical.Block)
    (selected : Nat) : Prop where
  source : Zcash.Block.Supported.ViewWireSpec ⟨raw, 0, raw.size⟩ blockView ⟨raw, raw.size, raw.size⟩
  atIndex : ∀ index < selected, ∃ view tx, OriginalPredecessor sha hash raw blockView block index view tx

/-- The actual ordered resolution relation is shared with the existing V5
preparation proof; it remains a claim relative to the supplied parent table. -/
abbrev ResolvedPredecessors := V5SignatureDigest.ResolvedPredecessors

/-- A spent outpoint names both a checked predecessor's identity and its exact
source output ordinal, including when output payloads are byte-identical. -/
def OriginalOutputAt (sha : LegacyHash) (hash : V6Hash) (raw : ByteArray)
    (blockView : Zcash.Block.Supported.View) (block : Zcash.Primitives.Historical.Block)
    (index : Nat) (point : OutPoint) (output : Output) : Prop :=
  ∃ (view : Supported.View) (tx : Transaction) (wireOutput : Transparent.Wire.OutputView),
    OriginalPredecessor sha hash raw blockView block index view tx ∧
    tx.hash = point.hash ∧ view.outputs[point.index.toNat]? = some wireOutput ∧
    output = ⟨wireOutput.value, wireOutput.scriptPubKey.extract raw⟩

/-- In input order, every resolved output is either the exact supplied-parent
entry or the output of a concrete earlier source-bound occurrence.  This does
not authenticate the source history of the supplied parent entries. -/
def OrderedOriginalOutputs (sha : LegacyHash) (hash : V6Hash) (raw : ByteArray)
    (blockView : Zcash.Block.Supported.View) (state : State) (block : Zcash.Primitives.Historical.Block)
    (selected : Nat) (inputs : List TxInput) (previous : List Output) : Prop :=
  ∀ (inputIndex : Nat) (output : Output), previous[inputIndex]? = some output → ∃ input : TxInput,
    inputs[inputIndex]? = some input ∧
      ((∃ coin : Utxo, state.utxos[input.point]? = some coin ∧ coin.output = output) ∨
        ∃ index < selected, OriginalOutputAt sha hash raw blockView block index input.point output)

end Zcash.Validation.Historical.V6SignatureDigest
