module

public import Zcash.Runtime.Historical.WorkerPreparation
public import Zcash.Runtime.Historical.WorkerStageProofs
public import Zcash.Runtime.Historical.Frames

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.WorkerResources

open Zcash.Chain.Historical.Branch Zcash.Chain.Historical.Selection Zcash.Validation.Historical

/-- `readMeasured`'s payload quota excludes the LF. A staged logical command
has one demand per segment, not a physical limit on the sum. -/
def frameNeed (lines : List String) : Nat := lines.foldr (fun line n => max line.utf8ByteSize n) 0

theorem frameNeed_covers {lines : List String} {line : String} (entered : line ∈ lines) :
    line.utf8ByteSize ≤ frameNeed lines := by
  induction lines with
  | nil => cases entered
  | cons head tail ih =>
    rcases List.mem_cons.mp entered with rfl | earlier
    · exact Nat.le_max_left ..
    · exact (ih earlier).trans (Nat.le_max_right ..)

/-- The quota computed from the segmented wire payloads admits each
non-delimiter in `readMeasured`, including the last byte of a maximal
segment. The LF itself is admitted even at equality. -/
theorem frameNeed_admits {lines : List String} {line : String} {ceiling used : Nat} {byte : UInt8}
    (entered : line ∈ lines) (funded : frameNeed lines ≤ ceiling)
    (position : used < line.utf8ByteSize) (payload : byte ≠ 10) :
    Frames.classifyByte ceiling used byte = .extend ∧
    Frames.classifyByte ceiling line.utf8ByteSize 10 = .finish :=
  ⟨Frames.classifyByte_payload (position.trans_le ((frameNeed_covers entered).trans funded)) payload,
    Frames.classifyByte_lf ..⟩

/-- Logical backing counts, not a claim about physical heap size. Persistent
maps and old suffixes may share storage. Neither the backing nor the input
bytes are bounded by the temporary frame/payload allowance. -/
structure ParentInventory where
  utxos : Nat
  scripts : Nat
  anchors : Nat
  nullifiers : Nat
  frontiers : Nat
  provenance : Nat
  headerWindow : Nat

def parentInventory (s : State) : ParentInventory :=
  ⟨s.utxos.size, s.utxos.toList.foldl (fun n coin => n + coin.2.output.scriptPubKey.size) 0,
    s.sprout.anchors.size + s.sapling.anchors.size + s.orchard.anchors.size + s.ironwood.anchors.size,
    s.sprout.nullifiers.size + s.sapling.nullifiers.size + s.orchard.nullifiers.size + s.ironwood.nullifiers.size,
    s.sprout.current.frontier.size + s.sapling.current.frontier.size + s.orchard.current.frontier.size +
      s.ironwood.current.frontier.size + s.sprout.anchors.toList.foldl (fun n tree => n + tree.2.frontier.size) 0,
    s.prefix.size, s.headers.size⟩

structure InputInventory where
  sourceBytes : Nat := 0
  suppliedRows : Nat := 0
  previousCoins : Nat := 0
  previousScripts : Nat := 0
  deriving DecidableEq

def inputInventory (xs : List Candidate) : InputInventory :=
  xs.foldr (fun candidate tail =>
    let rows := candidate.receipts
    { sourceBytes := candidate.source.raw.size + tail.sourceBytes
      suppliedRows := rows.length + tail.suppliedRows
      previousCoins := rows.foldl (fun n row => n + row.job.previousOutputs.length) tail.previousCoins
      previousScripts := rows.foldl (fun n row => row.job.previousOutputs.foldl
        (fun m coin => m + coin.scriptPubKey.size) n) tail.previousScripts }) {}

/-- Logical selection backing distinguishes notices (even unchecked ones),
contenders, the incumbent and the selected private replay. Edge slots are
counted per path; the worker does not need a copy of the shared ancestry. -/
structure SelectionInventory where
  notices : Nat
  tips : Nat
  incumbent : Nat
  contenderSlots : Nat
  undo : Nat
  replay : Nat
  source : InputInventory
  predecessor : ParentInventory

def selectionInventory (book : Book) (tip : Tip) (ancestor : Path) : SelectionInventory :=
  let blocks := replacement book tip
  ⟨book.notices.length, book.tips.length, book.current.active.records.length,
    book.tips.foldl (fun n t => n + t.path.records.length) 0,
    (handles book tip).length, blocks.length, inputInventory blocks, parentInventory ancestor.state⟩

/-- Staging's original input receipts and bytes are the counted inventory;
reverse insertion does not meter or reserve a second JSON copy. -/
theorem staged_inventory {stage owner undoCount blockCount budget undo blocks}
    (source : WorkerStage.Stage.Source stage owner undoCount blockCount budget undo blocks) :
    inputInventory stage.blocks.reverse = inputInventory blocks ∧ stage.next = undo.length + blocks.length := by
  rw [source.blockInput, List.reverse_reverse]
  exact ⟨rfl,source.position⟩

end Zcash.Runtime.Historical.BranchProbe.WorkerResources
