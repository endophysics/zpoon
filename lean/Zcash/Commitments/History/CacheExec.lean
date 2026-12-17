module

public import Zcash.Commitments.History.CacheSpec
public import Zcash.Commitments.History.FrontierExec

@[expose] public section

namespace Zcash.Commitments.History

open Zcash.Types
open Zcash.Encoding.Fields (Cursor appendLE)

namespace Cache

def readPeak (format : Format) (startHeight : Nat) (layout : PeakLayout)
    (wire : Historical.HistoryPeak) : Except Error Peak :=
  if wire.index ≠ layout.position ∨ ¬layout.EntryLinks then .error .geometry
  else if wire.entry.size ≠ format.entryBytes then .error .entryWidth
  else if ¬SourceEntryPrefix layout wire.entry then .error .entryKind
  else do
    let (node, next) ←
      (readNode format ⟨wire.entry, layout.entryPrefixBytes, wire.entry.size⟩).mapError Error.node
    let peak : Peak := ⟨layout, node⟩
    if ¬SourcePeakRange startHeight peak then .error .range
    else if ¬SourceEntryPadding wire.entry next.position next.remaining then .error .entryPadding
    else pure peak

/-- Walk only the expected layout; a supplied array is not copied (and any
extra entries are refused without traversing them). -/
def readPeaks (format : Format) (startHeight : Nat) (entries : Array Historical.HistoryPeak) :
    List PeakLayout → Nat → Except Error (List Peak)
  | [], index => if index = entries.size then .ok [] else .error .geometry
  | layout :: layouts, index =>
    match entries[index]? with
    | none => .error .geometry
    | some wire => do
      let peak ← readPeak format startHeight layout wire
      let rest ← readPeaks format startHeight entries layouts (index + 1)
      pure (peak :: rest)

def entryPrefix (layout : PeakLayout) : ByteArray :=
  if layout.level = 0 then appendLE ByteArray.empty 1 1
  else appendLE (appendLE (appendLE ByteArray.empty 1 0) 4 layout.leftChild) 4 layout.rightChild

def writePeak (format : Format) (startHeight : Nat) (peak : Peak) : Except Error Historical.HistoryPeak :=
  if ¬peak.layout.EntryLinks then .error .geometry
  else if ¬SourcePeakRange startHeight peak then .error .range
  else do
    let node ← (encodeNode format peak.node).mapError Error.node
    let body := entryPrefix peak.layout ++ node
    pure ⟨peak.layout.position, appendLE body (format.entryBytes - body.size) 0⟩

def writePeaks (format : Format) (startHeight : Nat) :
    List PeakLayout → List Peak → Array Historical.HistoryPeak → Except Error (Array Historical.HistoryPeak)
  | [], [], out => .ok out
  | layout :: layouts, peak :: peaks, out =>
    if peak.layout ≠ layout then .error .geometry
    else do
      let wire ← writePeak format startHeight peak
      writePeaks format startHeight layouts peaks (out.push wire)
  | _, _, _ => .error .geometry

end Cache

/-- Import a canonical padded cache for this nonempty epoch range. This
checks local shape, not its claimed root or the ancestry of its peaks. -/
def importPeaks (epoch : Epoch) (startHeight parentHeight : Nat)
    (history : Historical.History) : Except Error Frontier :=
  if history.branchId ≠ epoch.branch.toNat ∨
      Historical.entryBytes epoch.branch.toNat ≠ epoch.format.entryBytes then .error .branch
  else if history.leafCount = 0 then .error .empty
  else if 0xffffffff < history.nodeCount then .error .capacity
  else if history.nodeCount < history.leafCount then .error .geometry
  else if ¬CacheRange startHeight parentHeight history.leafCount then .error .range
  else if history.nodeCount ≠ persistentNodes history.leafCount then .error .geometry
  else do
    let peaks ← Cache.readPeaks epoch.format startHeight history.peaks (peakLayout history.leafCount) 0
    pure ⟨history.leafCount, history.nodeCount, peaks⟩

/-- Validate the supplied cache and recompute its claimed root over canonical
node messages. A self-consistent supplied cache is not authenticated ancestry. -/
def importPlan (epoch : Epoch) (startHeight parentHeight : Nat) (history : Historical.History) : Plan Frontier := do
  let frontier ← Plan.ofExcept (importPeaks epoch startHeight parentHeight history)
  let root ← rootPlan epoch frontier
  if root = history.root then pure frontier else .fail .rootMismatch

/-- Export the nonempty frontier under the retained historical cache contract.
The caller supplies the root obtained from `rootPlan`; this function checks
representation and does not hash a second time. -/
def exportHistory (epoch : Epoch) (frontier : Frontier) (root : Hash32) : Except Error Historical.History :=
  if Historical.entryBytes epoch.branch.toNat ≠ epoch.format.entryBytes then .error .branch
  else if frontier.leafCount = 0 then .error .empty
  else if 0xffffffff < frontier.nodeCount then .error .capacity
  else if frontier.nodeCount < frontier.leafCount then .error .geometry
  else if frontier.nodeCount ≠ persistentNodes frontier.leafCount then .error .geometry
  else
    match frontier.peaks.head? with
    | none => .error .geometry
    | some first => do
      let peaks ← Cache.writePeaks epoch.format first.node.firstHeight
        (peakLayout frontier.leafCount) frontier.peaks #[]
      pure ⟨epoch.branch.toNat, frontier.leafCount, frontier.nodeCount, root, peaks⟩

end Zcash.Commitments.History
