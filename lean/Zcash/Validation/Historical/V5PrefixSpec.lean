module

public import Zcash.Validation.Historical.SupportedBlockProjectionSpec
public import Zcash.Validation.Historical.V5SignatureDigestSpec

@[expose] public section

namespace Zcash.Validation.Historical.V5SignatureDigest

open Zcash.Encoding.Fields (Cursor)
open Zcash.Transaction
open Zcash.Types (Hash32 OutPoint)

abbrev LegacyHash := Zcash.Primitives.Sha256.Interpretation
abbrev V5Hash := Zcash.Primitives.Blake2b256.Interpretation

/-- The legacy branch commits the actual bounded occurrence bytes to a supplied
single-SHA interpretation twice; the same derived ID is installed in its DTO. -/
def LegacyPredecessor (sha : LegacyHash) (view : Supported.View) (tx : Transaction) : Prop :=
  let cursor := SupportedBlockProjection.restrictedCursor view
  ∃ (domain : Zcash.Transaction.Identity.PreV5.IdentityDomain view)
    (bounded : view.outputs.length ≤ UInt32.size) (id : Hash32),
    Zcash.Transaction.Identity.PreV5.Identity sha (Zcash.Transaction.Identity.PreV5.originalBytes cursor) id ∧
      tx = SupportedProjection.fields (fun _ => id) cursor view domain bounded

/-- One predecessor paired by ordinal with its original transaction. Its
identity and full retained DTO are source-derived, and each output is read at
its original ordinal even when two outputs have identical payloads. -/
structure OriginalPredecessor (sha : LegacyHash) (hash : V5Hash) (raw : ByteArray)
    (blockView : Zcash.Block.Supported.View) (block : Zcash.Primitives.Historical.Block)
    (index : Nat) (view : Supported.View) (tx : Transaction) : Prop where
  wireAt : blockView.transactions[index]? = some view
  dtoAt : block.transactions[index]? = some tx
  backing : view.cursor.bytes = raw
  projection : LegacyPredecessor sha view tx ∨
    ∃ v5, view = .v5 v5 ∧ V5ComputedProjection.BlockComputed hash raw blockView index v5 tx
  outputs : tx.outputs = view.outputs.map (fun out => ⟨out.value, out.scriptPubKey.extract raw⟩)

/-- Only indices strictly before the chosen transaction are predecessors. A
checked prefix does not authenticate the supplied header DTO or any suffix. -/
structure OriginalPrefix (sha : LegacyHash) (hash : V5Hash) (raw : ByteArray)
    (blockView : Zcash.Block.Supported.View) (block : Zcash.Primitives.Historical.Block)
    (selected : Nat) : Prop where
  source : Zcash.Block.Supported.ViewWireSpec ⟨raw, 0, raw.size⟩ blockView ⟨raw, raw.size, raw.size⟩
  atIndex : ∀ index < selected, ∃ view tx, OriginalPredecessor sha hash raw blockView block index view tx

/-- Output attribution before identifying the earlier transaction with original
bytes. It comes from actual insertion/removal, relative to the supplied parent. -/
def ResolvedPredecessors (state : State) (block : Zcash.Primitives.Historical.Block)
    (selected : Nat) (inputs : List TxInput) (previous : List Output) : Prop :=
  ∀ (inputIndex : Nat) (output : Output), previous[inputIndex]? = some output → ∃ input : TxInput,
    inputs[inputIndex]? = some input ∧
      ((∃ coin : Utxo, state.utxos[input.point]? = some coin ∧ coin.output = output) ∨
        ∃ (index : Nat) (tx : Transaction), index < selected ∧ block.transactions[index]? = some tx ∧
          tx.hash = input.point.hash ∧ tx.outputs[input.point.index.toNat]? = some output)

/-- A spent outpoint names both the checked predecessor's identity and the
specific original output ordinal; the script is extracted from the block. -/
def OriginalOutputAt (sha : LegacyHash) (hash : V5Hash) (raw : ByteArray)
    (blockView : Zcash.Block.Supported.View) (block : Zcash.Primitives.Historical.Block)
    (index : Nat) (point : OutPoint) (output : Output) : Prop :=
  ∃ (view : Supported.View) (tx : Transaction) (wireOutput : Transparent.Wire.OutputView),
    OriginalPredecessor sha hash raw blockView block index view tx ∧
    tx.hash = point.hash ∧ view.outputs[point.index.toNat]? = some wireOutput ∧
    output = ⟨wireOutput.value, wireOutput.scriptPubKey.extract raw⟩

/-- In input order, each resolved output is either the exact entry of the
supplied parent or the output of an earlier original occurrence. This relation
does not authenticate the history of the supplied parent entries. -/
def OrderedOriginalOutputs (sha : LegacyHash) (hash : V5Hash) (raw : ByteArray)
    (blockView : Zcash.Block.Supported.View) (state : State) (block : Zcash.Primitives.Historical.Block)
    (selected : Nat) (inputs : List TxInput) (previous : List Output) : Prop :=
  ∀ (inputIndex : Nat) (output : Output), previous[inputIndex]? = some output → ∃ input : TxInput,
    inputs[inputIndex]? = some input ∧
      ((∃ coin : Utxo, state.utxos[input.point]? = some coin ∧ coin.output = output) ∨
        ∃ index < selected, OriginalOutputAt sha hash raw blockView block index input.point output)

/-- The source-bound historical signing context. The empty coinbase context
and the ordinary vector come from the same real preparation. Parent-state,
header and unselected suffix fidelity are not conclusions. -/
def PreparedOriginalContext (sha : LegacyHash) (hash : V5Hash) (raw : ByteArray)
    (state : State) (block : Zcash.Primitives.Historical.Block) (index : Nat)
    (view : V5.View) (prepared : Prepared) (previous : List Output) : Prop :=
  ∃ blockView transaction, V5BlockOccurrence hash raw block blockView index view transaction ∧
    OriginalPrefix sha hash raw blockView block index ∧ PreparationBinding state block prepared ∧
    (index = 0 → previous = []) ∧
    (0 < index → ∃ before after spent total spentCoinbase,
      PreparedContextAt state block prepared index transaction before after previous ∧
      WholeResolvedInputs view transaction state.profile.consensus (state.height + 1)
        before.utxos spent previous total spentCoinbase ∧
      OrderedOriginalOutputs sha hash raw blockView state block index transaction.inputs previous)

end Zcash.Validation.Historical.V5SignatureDigest
