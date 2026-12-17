module

public import Zcash.Commitments.Historical
public import Zcash.Commitments.History.FrontierSpec

@[expose] public section

namespace Zcash.Commitments.History

open Zcash.Types
open Zcash.Encoding.Fields (byteAt littleEndianValue)

/-- The historical receipt width is the maximum node-data width plus the
internal-entry tag and two u32 child indices. Zebra's backing array instead
uses the largest of these widths regardless of the era. -/
def Format.entryBytes : Format → Nat
  | .v1 => 180
  | .v2 => 253
  | .v3 => 326

def PeakLayout.entryPrefixBytes (layout : PeakLayout) : Nat :=
  if layout.level = 0 then 1 else 9

/-- The internal peak's immediate children in persistent postorder, not the
positions of the adjacent cached peaks or indices into the cache array. -/
def PeakLayout.leftChild (layout : PeakLayout) : Nat := layout.position - layout.leaves

def PeakLayout.rightChild (layout : PeakLayout) : Nat := layout.position - 1

/-- An internal link must point strictly backwards and fit the native index
width. A leaf has no serialized child links. -/
def PeakLayout.EntryLinks (layout : PeakLayout) : Prop :=
  layout.position < 2 ^ 32 ∧ (layout.level ≠ 0 → layout.leaves ≤ layout.position)

instance (layout : PeakLayout) : Decidable layout.EntryLinks := by
  unfold PeakLayout.EntryLinks
  infer_instance

/-- Exact tag and (for an internal peak) two little-endian stored links. -/
def SourceEntryPrefix (layout : PeakLayout) (entry : ByteArray) : Prop :=
  if layout.level = 0 then littleEndianValue entry 0 1 = 1
  else littleEndianValue entry 0 1 = 0 ∧
    littleEndianValue entry 1 4 = layout.leftChild ∧
    littleEndianValue entry 5 4 = layout.rightChild

instance (layout : PeakLayout) (entry : ByteArray) : Decidable (SourceEntryPrefix layout entry) := by
  unfold SourceEntryPrefix
  infer_instance

/-- Strict zero padding over the unused part of the fixed-width entry. -/
def SourceEntryPadding (entry : ByteArray) (start : Nat) : Nat → Prop
  | 0 => True
  | count + 1 => byteAt entry start = some 0 ∧ SourceEntryPadding entry (start + 1) count

instance sourceEntryPaddingDecidable (entry : ByteArray) (start count : Nat) :
    Decidable (SourceEntryPadding entry start count) :=
  match count with
  | 0 => isTrue True.intro
  | count + 1 =>
    if h : byteAt entry start = some 0 then
      match sourceEntryPaddingDecidable entry (start + 1) count with
      | isTrue tail => isTrue ⟨h, tail⟩
      | isFalse tail => isFalse fun padding => tail padding.2
    else isFalse fun padding => h padding.1

/-- Exact absolute endpoints of the epoch-relative peak range. -/
def SourcePeakRange (startHeight : Nat) (peak : Peak) : Prop :=
  peak.node.firstHeight = startHeight + peak.layout.start ∧
  peak.node.lastHeight = startHeight + peak.layout.start + (peak.layout.leaves - 1)

instance (startHeight : Nat) (peak : Peak) : Decidable (SourcePeakRange startHeight peak) := by
  unfold SourcePeakRange
  infer_instance

/-- The bytes of a cache entry are a prefix, the exact message encoding of
the node, and zeroes up to the historical width. The prefix and padding are
not part of that message. This checks no leaf provenance. -/
structure SourceCachePeak (format : Format) (startHeight : Nat)
    (wire : Historical.HistoryPeak) (peak : Peak) : Prop where
  index : wire.index = peak.layout.position
  links : peak.layout.EntryLinks
  width : wire.entry.size = format.entryBytes
  framing : SourceEntryPrefix peak.layout wire.entry
  fits : Node.Fits format peak.node
  range : SourcePeakRange startHeight peak
  messageEnd : peak.layout.entryPrefixBytes + (sourceBytes format peak.node).size ≤ wire.entry.size
  message : wire.entry.extract peak.layout.entryPrefixBytes
    (peak.layout.entryPrefixBytes + (sourceBytes format peak.node).size) = sourceBytes format peak.node
  padding : SourceEntryPadding wire.entry
    (peak.layout.entryPrefixBytes + (sourceBytes format peak.node).size)
    (wire.entry.size - (peak.layout.entryPrefixBytes + (sourceBytes format peak.node).size))

/-- Pair the wire entries with exactly the returned peaks, in the same order. -/
inductive SourceCachePeaks (format : Format) (startHeight : Nat) :
    List Historical.HistoryPeak → List Peak → Prop where
  | nil : SourceCachePeaks format startHeight [] []
  | cons : SourceCachePeak format startHeight wire peak →
      SourceCachePeaks format startHeight wires peaks →
      SourceCachePeaks format startHeight (wire :: wires) (peak :: peaks)

/-- The supplied history must cover exactly the selected nonempty parent
epoch segment. Heights are not native indices and use the node's u64 codec. -/
def CacheRange (startHeight parentHeight leafCount : Nat) : Prop :=
  startHeight ≤ parentHeight ∧ leafCount = parentHeight - startHeight + 1

instance (startHeight parentHeight leafCount : Nat) :
    Decidable (CacheRange startHeight parentHeight leafCount) := by
  unfold CacheRange
  infer_instance

/-- Checked local representation only. Reconstruction of the claimed root
is a separate result, and neither claim implies a `SourceFrontier` over a
particular ordered ancestry. -/
structure SourceCache (epoch : Epoch) (startHeight parentHeight : Nat)
    (history : Historical.History) (frontier : Frontier) : Prop where
  branch : history.branchId = epoch.branch.toNat
  branchWidth : Historical.entryBytes epoch.branch.toNat = epoch.format.entryBytes
  nonempty : 0 < history.leafCount
  capacity : cacheCapacity history.leafCount = true
  range : CacheRange startHeight parentHeight history.leafCount
  persistent : history.nodeCount = persistentNodes history.leafCount
  leaves : frontier.leafCount = history.leafCount
  nodes : frontier.nodeCount = history.nodeCount
  layout : frontier.peaks.map Peak.layout = peakLayout history.leafCount
  entries : SourceCachePeaks epoch.format startHeight history.peaks.toList frontier.peaks

end Zcash.Commitments.History
