module

public import Zcash.Chain.Historical.UtxoProvenanceSpec
public import Zcash.Validation.Historical.UtxoOriginalSpec

@[expose] public section

namespace Zcash.Validation.Historical.UtxoProvenance

open Zcash.Primitives
open Zcash.Primitives.Historical (Block)
open Zcash.Transaction

/-- Byte certificates are indexed by the same recorded occurrence list as the
source inventory. A parser interpretation or a suffix supplied in isolation
does not supply this premise. -/
def CertifiedBlocks (sha : Sha256.Interpretation) (hash : Blake2b256.Interpretation)
    (blocks : List RecordedBlock) : Prop :=
  ∀ (index : Nat) (occurrence : RecordedBlock), blocks[index]? = some occurrence →
    OriginalBlock sha hash occurrence.raw occurrence.block

/-- A genesis-derived parent, with byte certificates for precisely the same
occurrences as its independent source history. This does not claim native
receipt validity or authenticate the recorded history as the public chain. -/
structure CertifiedParent (sha : Sha256.Interpretation) (hash : Blake2b256.Interpretation)
    (blocks : List RecordedBlock) (state : State) : Prop where
  projected : ProjectedHistory blocks state
  certified : CertifiedBlocks sha hash blocks
  invariant : StateInvariant state

/-- Every coin field comes from the actual output at the creator's ordinal;
the value and locking script are extracted from that original byte interval. -/
def OriginalCreation (sha : Sha256.Interpretation) (hash : Blake2b256.Interpretation)
    (raw : ByteArray) (blockView : Zcash.Block.Supported.View) (tx : Transaction) (origin : Creation) : Prop :=
  CreatedBy origin.location.height origin.location.transaction (origin.location.transaction == 0) tx origin ∧
  ∃ (view : Supported.View) (output : Transparent.Wire.OutputView),
    OriginalTransaction sha hash raw blockView origin.location.transaction view tx ∧
    origin.coin.coinbase = originalCoinbase view ∧
    view.outputs[origin.location.index]? = some output ∧ origin.coin.output = originalOutput raw output

/-- The block and transaction are the same installed occurrence, with the
original raw bytes, matching prefix entry, and exact creator coordinates. -/
def OriginalRecordedCreator (sha : Sha256.Interpretation) (hash : Blake2b256.Interpretation)
    (blocks : List RecordedBlock) (state : State) (origin : Creation) : Prop :=
  ∃ (index : Nat) (occurrence : RecordedBlock) (tx : Transaction) (view : Zcash.Block.Supported.View),
    blocks[index]? = some occurrence ∧ occurrence.height = index + 1 ∧
    origin.location.height = occurrence.height ∧ occurrence.height ≤ state.height ∧
    state.prefix[occurrence.height]? = some
      { height := occurrence.height, blockHash := occurrence.block.hash, rawSha256 := occurrence.block.rawSha256 } ∧
    occurrence.block.transactions[origin.location.transaction]? = some tx ∧
    OriginalBlock sha hash occurrence.raw occurrence.block ∧
    Zcash.Block.Supported.ViewWireSpec ⟨occurrence.raw, 0, occurrence.raw.size⟩ view
      ⟨occurrence.raw, occurrence.raw.size, occurrence.raw.size⟩ ∧
    OriginalCreation sha hash occurrence.raw view tx origin

/-- The creator is either a still-live accepted occurrence or an already
inserted positive-height occurrence of this candidate. -/
def ByteOrigin (sha : Sha256.Interpretation) (hash : Blake2b256.Interpretation)
    (blocks : List RecordedBlock) (state : State) (raw : ByteArray) (block : Block)
    (blockView : Zcash.Block.Supported.View) (ordinal : Nat) (events : Trace) (origin : Creation) : Prop :=
  (Live events origin ∧ OriginalRecordedCreator sha hash blocks state origin) ∨
  (origin.location.height = state.height + 1 ∧ origin.location.transaction < ordinal ∧
    ∃ tx, block.transactions[origin.location.transaction]? = some tx ∧
      OriginalCreation sha hash raw blockView tx origin)

/-- The actual ordered context and its unique live source at each input cut.
Parent sources and already-inserted candidate sources have disjoint heights.
This does not certify the candidate header or suffix or complete acceptance. -/
def HistoryDerivedContext (sha : Sha256.Interpretation) (hash : Blake2b256.Interpretation)
    (blocks : List RecordedBlock) (state : State) (raw : ByteArray) (block : Block)
    (blockView : Zcash.Block.Supported.View) (ordinal : Nat) (tx : Transaction) (previous : List Output) : Prop :=
  ∃ events coins,
    HistoryTrace state.profile.consensus blocks events ∧ Inventory events state.utxos ∧
    BlockContext state.profile.consensus (state.height + 1) events block.transactions ordinal tx coins ∧
    previous = coins.map (fun origin => origin.coin.output) ∧
    ∀ (input : Nat) (origin : Creation), coins[input]? = some origin →
      ByteOrigin sha hash blocks state raw block blockView ordinal events origin

end Zcash.Validation.Historical.UtxoProvenance
