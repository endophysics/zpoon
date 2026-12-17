module

public import Zcash.Chain.Historical.Spec
public import Zcash.Validation.Historical.UtxoProvenanceSpec

@[expose] public section

namespace Zcash.Validation.Historical.UtxoProvenance

open Zcash.Network.Historical (Consensus Profile)
open Zcash.Primitives.Historical (Block Receipt)
open Zcash.Chain.Historical (SourcePreparedStep)

/-- The transparent projection of a recorded accepted occurrence. Genesis
is the origin of the sequence, not a positive-height creator. Raw payloads
remain shared with their recorded block, not copied into individual coins. -/
structure RecordedBlock where
  raw : ByteArray
  block : Block
  height : Nat

/-- Unlike a reachability witness hiding its list, the occurrence sequence is
an index of this projection of the existing independent source effects. -/
inductive ProjectedHistory : List RecordedBlock → State → Prop where
  | genesis : GenesisOrigin profile block state → ProjectedHistory [] state
  | step (raw : ByteArray) : ProjectedHistory blocks before →
      SourcePreparedStep before block receivedAt prepared receipts after →
      ProjectedHistory (blocks ++ [⟨raw, block, before.height + 1⟩]) after

/-- Execute no table operations here: a segment spells the input and creation
events independently of the installed index. Only the genesis trace starts
from the empty inventory by definition. -/
inductive HistorySegment (consensus : Consensus) : Nat → Trace → List RecordedBlock → Trace → Prop where
  | empty : HistorySegment consensus height events [] events
  | cons : occurrence.height = height →
      BlockTrace consensus height before occurrence.block.transactions intermediate contexts →
      HistorySegment consensus (height + 1) intermediate rest after →
      HistorySegment consensus height before (occurrence :: rest) after

def HistoryTrace (consensus : Consensus) (blocks : List RecordedBlock) (events : Trace) : Prop :=
  HistorySegment consensus 1 [] blocks events

/-- Creator coordinates select the actual positive-height member at `height - 1`
and its serialized transaction/output ordinal. They do not select merely a
height-equivalent history or an entry with an equal-looking payload. -/
def RecordedCreator (blocks : List RecordedBlock) (origin : Creation) : Prop :=
  ∃ index occurrence, blocks[index]? = some occurrence ∧ occurrence.height = index + 1 ∧
    CreatedIn occurrence.height occurrence.block.transactions origin

/-- Every recorded positive-height occurrence is associated with its actual
accepted header and raw-byte identity in the installed prefix index. -/
def RecordedPrefix (blocks : List RecordedBlock) (state : State) : Prop :=
  ∀ (index : Nat) (occurrence : RecordedBlock), blocks[index]? = some occurrence →
    state.prefix[occurrence.height]? = some {
      height := occurrence.height, blockHash := occurrence.block.hash, rawSha256 := occurrence.block.rawSha256 }

/-- Projected inventory validity at the completed accepted cut. A separately
supplied import is not a genesis-derived witness of this relation. -/
def HistoricalInventory (blocks : List RecordedBlock) (state : State) : Prop :=
  ∃ events, HistoryTrace state.profile.consensus blocks events ∧ Inventory events state.utxos

end Zcash.Validation.Historical.UtxoProvenance
