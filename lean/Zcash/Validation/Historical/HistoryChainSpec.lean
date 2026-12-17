module

public import Zcash.Commitments.History.CacheSpec
public import Zcash.Validation.Historical.HistorySpec

@[expose] public section

namespace Zcash.Validation.Historical.CheckedHistory

open Zcash.Types Zcash.Primitives.Historical Zcash.Commitments.History
open Zcash.Primitives.Blake2b256 (Interpretation)

/-- Chronological accepted-candidate data for proofs only. The worker's cache
never retains these sequences and does not replay them to append a leaf. -/
structure AcceptedOccurrence where
  raw : ByteArray
  block : Block
  height : Nat
  roots : PoolRoots

/-- Every node is bound to the corresponding accepted occurrence and to
that block's installed post-pool roots. No root or leaf is chosen by an MMR
receipt. -/
inductive EpochLeaves (format : Format) : List AcceptedOccurrence → List Node → Prop where
  | nil : EpochLeaves format [] []
  | cons : SourceLeaf format (sourceLeafFields format occurrence.height occurrence.block occurrence.roots) node →
      EpochLeaves format rest nodes → EpochLeaves format (occurrence :: rest) (node :: nodes)

/-- Ancestry and root meaning are additional to the local cache bytes. The
cache covers exactly the selected absolute interval, not a length-equivalent
window in a different deployment or epoch. -/
def InterpretedCache (hash : Interpretation) (selected : Window) (height : Nat) (leaves : List Node)
    (history : Zcash.Commitments.Historical.History) : Prop :=
  ∃ frontier, SourceFrontier hash selected.epoch leaves frontier ∧
    SourceRoot hash selected.epoch frontier history.root ∧
    SourceCache selected.epoch selected.start height history frontier

/-- Block height is one plus the ordinal in the positive-height accepted
sequence. This concerns original occurrences, not persistent MMR positions. -/
def Chronological (blocks : List AcceptedOccurrence) : Prop :=
  ∀ index occurrence, blocks[index]? = some occurrence → occurrence.height = index + 1

/-- For a state after block `h`, the source range includes the last selected
activation at or before `h`. The candidate header, in contrast, refers to
this relation on its predecessor. -/
def HistoryOf (hash : Interpretation) (blocks : List AcceptedOccurrence) (state : State) : Prop :=
  blocks.length = state.height ∧ Chronological blocks ∧
    match sourceWindowAt state.profile.consensus state.height with
    | none => state.history = none
    | some selected => ∃ history leaves,
      state.history = some history ∧
      EpochLeaves selected.epoch.format (blocks.drop (selected.start - 1)) leaves ∧
      InterpretedCache hash selected state.height leaves history

/-- Residual native obligations with exact order/shape. Only the MMR job's
meaning is omitted: checks of its coverage and full value are not omitted. -/
def ExactRemainingNativeMeanings (primitives : HistoricalPrimitives) (context : NativeBlockContext)
    (prepared : Prepared) : List Job → List Receipt → Prop
  | [], [] => True
  | job :: jobs, receipt :: receipts =>
    SourceReceiptShape prepared job receipt ∧
    (job.kind ≠ .historyAppend → SourceNativeJob primitives context job receipt) ∧
    ExactRemainingNativeMeanings primitives context prepared jobs receipts
  | _, _ => False

end Zcash.Validation.Historical.CheckedHistory
