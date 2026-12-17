module

public import Zcash.Commitments.History.CacheExec
public import Zcash.Commitments.History.NodeProofs
public import Zcash.Commitments.History.FrontierProofs
public import Zcash.Encoding.Fields.CompositionProofs

@[expose] public section

namespace Zcash.Commitments.History

open Zcash.Types
open Zcash.Encoding.Fields

attribute [local simp] bind pure Except.bind Except.pure

namespace Cache

private theorem guard_ok {p : Prop} [Decidable p] {α : Type} {error : Error}
    {rest : Except Error α} {out : α} :
    (if p then .error error else rest) = .ok out ↔ ¬p ∧ rest = .ok out := by
  by_cases h : p <;> simp [h]

private theorem readPeak_sound {format : Format} {startHeight : Nat} {layout : PeakLayout}
    {wire : Historical.HistoryPeak} {peak : Peak}
    (h : readPeak format startHeight layout wire = .ok peak) :
    peak.layout = layout ∧ SourceCachePeak format startHeight wire peak := by
  unfold readPeak at h
  simp only [guard_ok, not_or, Decidable.not_not] at h
  obtain ⟨⟨index, links⟩, width, framing, h⟩ := h
  let cursor : Cursor := ⟨wire.entry, layout.entryPrefixBytes, wire.entry.size⟩
  change ((readNode format cursor).mapError Error.node >>= fun result => _) = .ok peak at h
  cases decoded : readNode format cursor with
  | error error => simp [decoded, Except.mapError] at h
  | ok pair =>
    obtain ⟨node, next⟩ := pair
    simp only [decoded, Except.mapError, bind, Except.bind, guard_ok, Decidable.not_not,
      pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨range, padding, rfl⟩ := h
    obtain ⟨fits, ⟨_, advance, within⟩, message⟩ := readNode_sound decoded
    have pos : next.position = layout.entryPrefixBytes + (sourceBytes format node).size :=
      congrArg Cursor.position advance
    refine ⟨rfl, index, links, width, framing, fits, range, ?_, ?_, ?_⟩
    · simpa only [cursor, pos] using within
    · simpa only [cursor, pos] using message
    · rw [Cursor.remaining, advance] at padding
      exact padding

private theorem readPeaks_sound {format : Format} {startHeight : Nat}
    {entries : Array Historical.HistoryPeak} {layouts : List PeakLayout} {index : Nat}
    {peaks : List Peak} (h : readPeaks format startHeight entries layouts index = .ok peaks) :
    peaks.map Peak.layout = layouts ∧ SourceCachePeaks format startHeight (entries.toList.drop index) peaks := by
  induction layouts generalizing index peaks with
  | nil =>
    simp only [readPeaks] at h
    split at h
    · rename_i hindex
      cases h
      simp only [hindex, ← Array.length_toList, List.drop_length]
      exact ⟨rfl, .nil⟩
    · cases h
  | cons layout layouts ih =>
    cases hw : entries[index]? with
    | none => simp [readPeaks, hw] at h
    | some wire =>
      cases hp : readPeak format startHeight layout wire with
      | error error => simp [readPeaks, hw, hp] at h
      | ok peak =>
        cases hr : readPeaks format startHeight entries layouts (index + 1) with
        | error error => simp [readPeaks, hw, hp, hr] at h
        | ok rest =>
          simp only [readPeaks, hw, hp, hr, bind, Except.bind, pure, Except.pure,
            Except.ok.injEq] at h
          subst peaks
          obtain ⟨layoutEq, peakSound⟩ := readPeak_sound hp
          obtain ⟨layoutsEq, restSound⟩ := ih hr
          refine ⟨by simp [layoutEq, layoutsEq], ?_⟩
          have drop : entries.toList.drop index = wire :: entries.toList.drop (index + 1) := by
            have get : entries.toList[index]? = some wire := by simpa using hw
            simpa [get] using
              (List.drop_eq_getElem?_toList_append (l := entries.toList) (i := index))
          rw [drop]
          exact .cons peakSound restSound

private theorem entryPrefix_size (layout : PeakLayout) :
    (entryPrefix layout).size = layout.entryPrefixBytes := by
  by_cases h : layout.level = 0 <;>
    simp [entryPrefix, PeakLayout.entryPrefixBytes, h, appendLE_size]

private theorem littleEndian_append (bytes tail : ByteArray) (offset width : Nat)
    (within : offset + width ≤ bytes.size) :
    littleEndianValue (bytes ++ tail) offset width = littleEndianValue bytes offset width := by
  induction width generalizing offset with
  | zero => rfl
  | succ width ih =>
    rw [littleEndianValue_succ, littleEndianValue_succ]
    rw [show byteValue (bytes ++ tail) offset = byteValue bytes offset from by
      unfold byteValue
      rw [byteAt_append_prefix _ _ _ (by omega)]]
    rw [ih (offset + 1) (by omega)]

private theorem littleEndian_appendLE (out : ByteArray) {offset count : Nat}
    (width value : Nat) (within : offset + count ≤ out.size) :
    littleEndianValue (appendLE out width value) offset count = littleEndianValue out offset count := by
  rw [appendLE_prefix, littleEndian_append _ _ _ _ within]

private theorem entryPrefix_framing (layout : PeakLayout) (tail : ByteArray) (links : layout.EntryLinks) :
    SourceEntryPrefix layout (entryPrefix layout ++ tail) := by
  by_cases h : layout.level = 0
  · simp only [SourceEntryPrefix, entryPrefix, h, ite_true]
    have small : 0 + 1 ≤ (appendLE ByteArray.empty 1 1).size := by simp [appendLE_size]
    rw [littleEndian_append _ _ _ _ small]
    simpa using appendLE_value ByteArray.empty 1 1
  · simp only [SourceEntryPrefix, entryPrefix, h, ite_false]
    have leftBound : layout.leftChild < 256 ^ 4 := by
      have := links.1
      unfold PeakLayout.leftChild
      omega
    have rightBound : layout.rightChild < 256 ^ 4 := by
      have := links.1
      unfold PeakLayout.rightChild
      omega
    let tag := appendLE ByteArray.empty 1 0
    let left := appendLE tag 4 layout.leftChild
    let right := appendLE left 4 layout.rightChild
    have tagSize : tag.size = 1 := by simp [tag, appendLE_size]
    have leftSize : left.size = 5 := by simp [left, appendLE_size, tagSize]
    have rightSize : right.size = 9 := by simp [right, appendLE_size, leftSize]
    change littleEndianValue (right ++ tail) 0 1 = 0 ∧
      littleEndianValue (right ++ tail) 1 4 = layout.leftChild ∧
      littleEndianValue (right ++ tail) 5 4 = layout.rightChild
    constructor
    · rw [littleEndian_append right tail 0 1 (by omega)]
      rw [show right = appendLE left 4 layout.rightChild from rfl,
        littleEndian_appendLE left 4 layout.rightChild (by omega)]
      rw [show left = appendLE tag 4 layout.leftChild from rfl,
        littleEndian_appendLE tag 4 layout.leftChild (by omega)]
      exact appendLE_value ByteArray.empty 1 0
    · constructor
      · rw [littleEndian_append right tail 1 4 (by omega)]
        rw [show right = appendLE left 4 layout.rightChild from rfl,
          littleEndian_appendLE left 4 layout.rightChild (by omega)]
        have hleft := appendLE_value tag 4 layout.leftChild
        simpa only [tagSize, Nat.mod_eq_of_lt leftBound] using hleft
      · rw [littleEndian_append right tail 5 4 (by omega)]
        have hright := appendLE_value left 4 layout.rightChild
        simpa only [leftSize, Nat.mod_eq_of_lt rightBound] using hright

private theorem padding_appendLE_zero (body : ByteArray) (count : Nat) :
    SourceEntryPadding (appendLE body count 0) body.size count := by
  induction count generalizing body with
  | zero => trivial
  | succ count ih =>
    change byteAt (appendLE (body.push 0) count 0) body.size = some 0 ∧
      SourceEntryPadding (appendLE (body.push 0) count 0) (body.size + 1) count
    refine ⟨?_, by simpa only [ByteArray.size_push] using ih (body.push 0)⟩
    rw [appendLE_prefix, byteAt_append_prefix _ _ _ (by simp)]
    have within : body.size < (body.push 0).size := by simp
    rw [byteAt, getElem?_pos (body.push 0) body.size within,
      ← getElem!_pos (body.push 0) body.size within, ByteArray.getElem!_push_eq]

private theorem readPeak_writePeak {format : Format} {startHeight : Nat}
    {peak : Peak} {wire : Historical.HistoryPeak}
    (h : writePeak format startHeight peak = .ok wire) : readPeak format startHeight peak.layout wire = .ok peak := by
  unfold writePeak at h
  simp only [guard_ok, Decidable.not_not] at h
  obtain ⟨links, range, h⟩ := h
  cases enc : encodeNode format peak.node with
  | error error => simp [enc, Except.mapError] at h
  | ok node =>
    simp only [enc, Except.mapError, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    subst wire
    obtain ⟨fits, rfl⟩ := encodeNode_eq_ok_iff.mp enc
    let framing := entryPrefix peak.layout
    let message := sourceBytes format peak.node
    let body := framing ++ message
    let count := format.entryBytes - body.size
    let raw := appendLE body count 0
    have bodyBound : body.size ≤ format.entryBytes := by
      have hwidth := (sourceBytes_width fits).2
      have framingBound : framing.size ≤ 9 := by
        rw [entryPrefix_size]
        unfold PeakLayout.entryPrefixBytes
        split <;> decide
      have formatWidth : format.entryBytes = format.nodeMaxBytes + 9 := by cases format <;> rfl
      simp only [body, ByteArray.size_append, formatWidth]
      change message.size ≤ format.nodeMaxBytes at hwidth
      omega
    have width : raw.size = format.entryBytes := by
      rw [show raw = appendLE body count 0 from rfl, appendLE_size]
      dsimp only [count]
      omega
    have framingSize : framing.size = peak.layout.entryPrefixBytes := entryPrefix_size _
    let zeros := appendLE ByteArray.empty count 0
    have rawEq : raw = framing ++ message ++ zeros := appendLE_prefix body count 0
    have headOk : SourceEntryPrefix peak.layout raw := by
      rw [rawEq, ByteArray.append_assoc]
      exact entryPrefix_framing _ _ links
    have nodeOk : readNode format ⟨raw, peak.layout.entryPrefixBytes, raw.size⟩ =
        .ok (peak.node, (⟨raw, peak.layout.entryPrefixBytes, raw.size⟩ : Cursor).advance message.size) := by
      rw [← framingSize, rawEq]
      exact readNode_sourceBytes format peak.node framing zeros fits
    have padding : SourceEntryPadding raw (peak.layout.entryPrefixBytes + message.size)
        (raw.size - (peak.layout.entryPrefixBytes + message.size)) := by
      have size : raw.size - body.size = count := by simp [raw, appendLE_size]
      have padding := padding_appendLE_zero body count
      change SourceEntryPadding raw body.size count at padding
      simpa only [body, ByteArray.size_append, framingSize] using
        (size.symm ▸ padding : SourceEntryPadding raw body.size (raw.size - body.size))
    change readPeak format startHeight peak.layout ⟨peak.layout.position, raw⟩ = .ok peak
    unfold readPeak
    rw [ite_eq_right (by simp [links]), ite_eq_right (not_not_intro width),
      ite_eq_right (not_not_intro headOk), nodeOk]
    simp [Except.mapError, Cursor.advance, Cursor.remaining, range, padding]

private theorem leSlice (bytes : ByteArray) (offset width value : Nat)
    (bounded : offset + width ≤ bytes.size) (word : littleEndianValue bytes offset width = value) :
    bytes.extract offset (offset + width) = appendLE ByteArray.empty width value :=
  appendLE_extract_of_spec (cursor := ⟨bytes, offset, bytes.size⟩)
    (next := ⟨bytes, offset + width, bytes.size⟩)
    ⟨⟨⟨by change offset ≤ bytes.size; omega, Nat.le_refl _⟩, rfl, bounded⟩, word.symm⟩

private theorem prefixSlice {layout : PeakLayout} {bytes : ByteArray}
    (within : layout.entryPrefixBytes ≤ bytes.size) (framing : SourceEntryPrefix layout bytes) :
    bytes.extract 0 layout.entryPrefixBytes = entryPrefix layout := by
  by_cases leaf : layout.level = 0
  · simp only [PeakLayout.entryPrefixBytes, entryPrefix, SourceEntryPrefix, leaf, ite_true] at *
    exact leSlice bytes 0 1 1 within framing
  · simp only [PeakLayout.entryPrefixBytes, entryPrefix, SourceEntryPrefix, leaf, ite_false] at *
    obtain ⟨tag, left, right⟩ := framing
    rw [ByteArray.extract_eq_extract_append_extract 5 (by omega) (by omega),
      ByteArray.extract_eq_extract_append_extract (i := 0) 1 (by omega) (by omega),
      leSlice bytes 0 1 0 (by omega) tag, leSlice bytes 1 4 _ (by omega) left,
      leSlice bytes 5 4 _ (by omega) right]
    rw [appendLE_prefix (appendLE (appendLE ByteArray.empty 1 0) 4 layout.leftChild),
      appendLE_prefix (appendLE ByteArray.empty 1 0)]

private theorem padding_zero_value {bytes : ByteArray} {start count : Nat}
    (padding : SourceEntryPadding bytes start count) :
    littleEndianValue bytes start count = 0 := by
  induction count generalizing start with
  | zero => rfl
  | succ count ih =>
    change byteAt bytes start = some 0 ∧ SourceEntryPadding bytes (start + 1) count at padding
    simp [littleEndianValue, byteValue, padding.1, ih padding.2]

private theorem writePeak_complete {format : Format} {startHeight : Nat}
    {peak : Peak} {wire : Historical.HistoryPeak}
    (source : SourceCachePeak format startHeight wire peak) :
    writePeak format startHeight peak = .ok wire := by
  let head := peak.layout.entryPrefixBytes
  let body := entryPrefix peak.layout ++ sourceBytes format peak.node
  have size : body.size = head + (sourceBytes format peak.node).size := by
    simp only [body, ByteArray.size_append, entryPrefix_size, head]
  have stops : body.size ≤ wire.entry.size := by rw [size]; exact source.messageEnd
  have nodeSlice : wire.entry.extract head body.size = sourceBytes format peak.node := by
    rw [size]
    exact source.message
  have headSlice : wire.entry.extract 0 head = entryPrefix peak.layout := by
    exact prefixSlice (Nat.le_trans (Nat.le_add_right _ _) source.messageEnd) source.framing
  have tailSlice : wire.entry.extract body.size wire.entry.size =
      appendLE ByteArray.empty (wire.entry.size - body.size) 0 := by
    have padding : SourceEntryPadding wire.entry body.size (wire.entry.size - body.size) := by
      rw [size]
      exact source.padding
    simpa only [Nat.add_sub_of_le stops] using
      leSlice wire.entry body.size (wire.entry.size - body.size) 0 (by omega) (padding_zero_value padding)
  have raw : wire.entry = appendLE body (format.entryBytes - body.size) 0 := by
    rw [← source.width, appendLE_prefix]
    calc
      wire.entry = (wire.entry.extract 0 head ++ wire.entry.extract head body.size) ++
          wire.entry.extract body.size wire.entry.size := by
        rw [← ByteArray.extract_eq_extract_append_extract head (by omega) (by omega : head ≤ body.size),
          ← ByteArray.extract_eq_extract_append_extract body.size (by omega) stops, ByteArray.extract_zero_size]
      _ = _ := by rw [headSlice, nodeSlice, tailSlice]
  have encoded : encodeNode format peak.node = .ok (sourceBytes format peak.node) :=
    encodeNode_eq_ok_iff.mpr ⟨source.fits, rfl⟩
  have result : (⟨peak.layout.position, appendLE body (format.entryBytes - body.size) 0⟩ :
      Historical.HistoryPeak) = wire := by
    rw [← source.index, ← raw]
  simpa [writePeak, source.links, source.range, encoded, Except.mapError, body] using result

private theorem sourceWires_nil {format : Format} {startHeight : Nat}
    {wires : List Historical.HistoryPeak} (h : SourceCachePeaks format startHeight wires []) : wires = [] := by
  cases h
  rfl

private theorem readPeaks_complete {format : Format} {startHeight : Nat}
    {entries : Array Historical.HistoryPeak} {index : Nat} {peaks : List Peak}
    (bounded : index ≤ entries.size)
    (source : SourceCachePeaks format startHeight (entries.toList.drop index) peaks) :
    readPeaks format startHeight entries (peaks.map Peak.layout) index = .ok peaks := by
  induction peaks generalizing index with
  | nil =>
    have empty := sourceWires_nil source
    have eq : index = entries.size := by
      have lower := List.drop_eq_nil_iff.mp empty
      simp only [Array.length_toList] at lower
      omega
    simp [readPeaks, eq]
  | cons peak rest ih =>
    cases hw : entries[index]? with
    | none =>
      have ge := Array.getElem?_eq_none_iff.mp hw
      rw [List.drop_of_length_le (by simpa using ge)] at source
      cases source
    | some wire =>
      obtain ⟨before, _⟩ := Array.getElem?_eq_some_iff.mp hw
      have drop : entries.toList.drop index = wire :: entries.toList.drop (index + 1) := by
        have get : entries.toList[index]? = some wire := by simpa using hw
        simpa [get] using
          (List.drop_eq_getElem?_toList_append (l := entries.toList) (i := index))
      rw [drop] at source
      cases source with
      | cons first tail =>
        have hd := readPeak_writePeak (writePeak_complete first)
        simp [readPeaks, hw, hd, ih (by omega) tail]

private theorem writePeaks_complete {format : Format} {startHeight : Nat}
    {wires : List Historical.HistoryPeak} {peaks : List Peak}
    (source : SourceCachePeaks format startHeight wires peaks) (out : Array Historical.HistoryPeak) :
    writePeaks format startHeight (peaks.map Peak.layout) peaks out = .ok (out ++ wires.toArray) := by
  induction source generalizing out with
  | nil => simp [writePeaks]
  | cons first tail ih =>
    simp only [List.map_cons, writePeaks, ne_eq, not_true_eq_false, ite_false, bind, Except.bind,
      writePeak_complete first, ih]
    congr 1
    apply Array.toList_inj.mp
    simp

private theorem writePeaks_sound {format : Format} {startHeight : Nat} {layouts : List PeakLayout}
    {peaks : List Peak} {out entries : Array Historical.HistoryPeak}
    (h : writePeaks format startHeight layouts peaks out = .ok entries) :
    ∃ wires, entries.toList = out.toList ++ wires ∧ peaks.map Peak.layout = layouts ∧
      SourceCachePeaks format startHeight wires peaks := by
  induction layouts generalizing peaks out with
  | nil =>
    cases peaks with
    | nil => cases h; exact ⟨[], by simp, rfl, .nil⟩
    | cons => cases h
  | cons layout layouts ih =>
    cases peaks with
    | nil => cases h
    | cons peak rest =>
      simp only [writePeaks, guard_ok, ne_eq, Decidable.not_not] at h
      obtain ⟨layoutEq, h⟩ := h
      cases hw : writePeak format startHeight peak with
      | error error => simp [hw] at h
      | ok wire =>
        have tail : writePeaks format startHeight layouts rest (out.push wire) = .ok entries := by
          simpa only [hw, bind, Except.bind] using h
        obtain ⟨wires, hentries, hlayouts, hrest⟩ := ih tail
        exact ⟨wire :: wires, by simpa [List.append_assoc] using hentries,
          by simp [layoutEq, hlayouts], .cons (readPeak_sound (readPeak_writePeak hw)).2 hrest⟩

private theorem readPeak_node {format : Format} {startHeight : Nat} {layout : PeakLayout}
    {wire : Historical.HistoryPeak} {peak : Peak}
    (h : readPeak format startHeight layout wire = .ok peak) :
    ∃ next, readNode format ⟨wire.entry, layout.entryPrefixBytes, wire.entry.size⟩ =
      .ok (peak.node, next) := by
  unfold readPeak at h
  simp only [guard_ok] at h
  obtain ⟨_, _, _, h⟩ := h
  cases decoded : readNode format ⟨wire.entry, layout.entryPrefixBytes, wire.entry.size⟩ with
  | error error => simp [decoded, Except.mapError] at h
  | ok pair =>
    obtain ⟨node, next⟩ := pair
    simp only [decoded, Except.mapError, bind, Except.bind, pure, Except.pure,
      guard_ok, Except.ok.injEq] at h
    obtain ⟨_, _, rfl⟩ := h
    exact ⟨next, rfl⟩

private theorem sourcePeaks_unique {format : Format} {start₁ start₂ : Nat}
    {wires : List Historical.HistoryPeak} {peaks₁ peaks₂ : List Peak}
    (left : SourceCachePeaks format start₁ wires peaks₁)
    (right : SourceCachePeaks format start₂ wires peaks₂)
    (layouts : peaks₁.map Peak.layout = peaks₂.map Peak.layout) :
    peaks₁ = peaks₂ := by
  induction left generalizing peaks₂ with
  | nil => cases right; rfl
  | @cons wire older wires rest head tail ih =>
    cases right with
    | @cons _ newer _ next head' tail' =>
      have ⟨layout, restLayout⟩ := List.cons.inj layouts
      obtain ⟨_, decoded⟩ := readPeak_node (readPeak_writePeak (writePeak_complete head))
      obtain ⟨_, decoded'⟩ := readPeak_node (readPeak_writePeak (writePeak_complete head'))
      rw [layout, decoded'] at decoded
      have node := congrArg Prod.fst (Except.ok.inj decoded)
      have peakEq : older = newer := by
        cases older; cases newer; simp_all
      rw [peakEq, ih tail' restLayout]

private theorem sourcePeaks_range {format : Format} {startHeight : Nat}
    {wires : List Historical.HistoryPeak} {peaks : List Peak} {peak : Peak}
    (source : SourceCachePeaks format startHeight wires peaks) (member : peak ∈ peaks) :
    SourcePeakRange startHeight peak := by
  induction source with
  | nil => simp at member
  | cons first _ ih =>
    rcases List.mem_cons.mp member with rfl | tail
    · exact first.range
    · exact ih tail

end Cache

/-- A successful shape-only import binds the exact ordered geometry and each
peak's raw message, not the ancestry or the claimed root. -/
theorem importPeaks_sound {epoch : Epoch} {startHeight parentHeight : Nat} {history : Historical.History}
    {frontier : Frontier} (h : importPeaks epoch startHeight parentHeight history = .ok frontier) :
    SourceCache epoch startHeight parentHeight history frontier := by
  unfold importPeaks at h
  simp only [Cache.guard_ok, not_or, Decidable.not_not] at h
  obtain ⟨⟨branch, width⟩, nonempty, capacity, _, range, persistent, h⟩ := h
  cases decoded : Cache.readPeaks epoch.format startHeight history.peaks (peakLayout history.leafCount) 0 with
  | error error => simp [decoded] at h
  | ok peaks =>
    simp only [decoded, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    subst frontier
    obtain ⟨layout, entries⟩ := Cache.readPeaks_sound decoded
    have cap : cacheCapacity history.leafCount = true :=
      decide_eq_true (persistent ▸ Nat.le_of_not_gt capacity)
    exact ⟨branch, width, Nat.pos_of_ne_zero nonempty, cap, range,
      persistent, rfl, rfl, layout, by simpa using entries⟩

/-- The append cache size is bounded by the pinned unsigned 32-bit native
stored-count domain. This is not a consensus validity bound. -/
theorem SourceCache.nativeNodeCount_le {epoch : Epoch} {startHeight parentHeight : Nat}
    {history : Historical.History} {frontier : Frontier}
    (h : SourceCache epoch startHeight parentHeight history frontier) : history.nodeCount ≤ 0xffffffff := by
  rw [h.persistent]
  exact of_decide_eq_true h.capacity

/-- Every checked peak has the exact absolute range assigned by its layout. -/
theorem SourceCache.peak_range {epoch : Epoch} {startHeight parentHeight : Nat}
    {history : Historical.History} {frontier : Frontier} {peak : Peak}
    (source : SourceCache epoch startHeight parentHeight history frontier) (member : peak ∈ frontier.peaks) :
    SourcePeakRange startHeight peak :=
  Cache.sourcePeaks_range source.entries member

theorem SourceCache.firstHeight {epoch : Epoch} {startHeight parentHeight : Nat}
    {history : Historical.History} {frontier : Frontier} {first : Peak}
    (source : SourceCache epoch startHeight parentHeight history frontier)
    (head : frontier.peaks.head? = some first) : first.node.firstHeight = startHeight := by
  have hrange := (source.peak_range (List.mem_of_head? head)).1
  obtain ⟨rest, peaks⟩ := List.head?_eq_some_iff.mp head
  have layout := peakLayout_exact history.leafCount
  rw [← source.layout, peaks, List.map_cons] at layout
  simpa [layout.first_start] using hrange

theorem SourceCache.lastHeight {epoch : Epoch} {startHeight parentHeight : Nat}
    {history : Historical.History} {frontier : Frontier} {last : Peak}
    (source : SourceCache epoch startHeight parentHeight history frontier)
    (tail : frontier.peaks.getLast? = some last) : last.node.lastHeight = parentHeight := by
  have hrange := (source.peak_range (List.mem_of_getLast? tail)).2
  have layout := peakLayout_exact history.leafCount
  rw [← source.layout] at layout
  have peakEnd := layout.last_end (peak := last.layout) (by simp [tail])
  have width : 0 < last.layout.leaves := Nat.pow_pos (by decide)
  have ⟨order, count⟩ := source.range
  omega

/-- The computed root must equal the supplied root, under the stated hash
interpretation, after all shape checks succeed. -/
theorem importPlan_eq_ok_iff {hash : Zcash.Primitives.Blake2b256.Interpretation} {epoch : Epoch}
    {startHeight parentHeight : Nat} {history : Historical.History} {frontier : Frontier} :
    Plan.eval hash (importPlan epoch startHeight parentHeight history) = .ok frontier ↔
      importPeaks epoch startHeight parentHeight history = .ok frontier ∧
      Plan.eval hash (rootPlan epoch frontier) = .ok history.root := by
  have evalBind {α β : Type} (p : Plan α) (next : α → Plan β) :
      Plan.eval hash (Plan.bind p next) =
        Except.bind (Plan.eval hash p) (fun v => Plan.eval hash (next v)) :=
    Plan.eval_bind hash p next
  unfold importPlan
  simp only [bind, evalBind, Plan.eval_ofExcept]
  constructor
  · intro h
    cases hi : importPeaks epoch startHeight parentHeight history with
    | error error => simp [Except.bind, hi] at h
    | ok value =>
      cases hr : Plan.eval hash (rootPlan epoch value) with
      | error error => simp [Except.bind, hi, hr] at h
      | ok root =>
        by_cases same : root = history.root
        · simp [Except.bind, hi, hr, same, Plan.eval] at h
          subst frontier
          exact ⟨rfl, hr.trans (congrArg Except.ok same)⟩
        · simp [Except.bind, hi, hr, same, Plan.eval] at h
  · rintro ⟨hi, hr⟩
    simp [Except.bind, hi, hr, Plan.eval]

theorem importPlan_sound {hash : Zcash.Primitives.Blake2b256.Interpretation} {epoch : Epoch}
    {startHeight parentHeight : Nat} {history : Historical.History} {frontier : Frontier}
    (h : Plan.eval hash (importPlan epoch startHeight parentHeight history) = .ok frontier) :
    SourceCache epoch startHeight parentHeight history frontier ∧
    Plan.eval hash (rootPlan epoch frontier) = .ok history.root := by
  obtain ⟨shape, root⟩ := importPlan_eq_ok_iff.mp h
  exact ⟨importPeaks_sound shape, root⟩

theorem importPlan_sourceRoot {hash : Zcash.Primitives.Blake2b256.Interpretation} {epoch : Epoch}
    {startHeight parentHeight : Nat} {history : Historical.History} {frontier : Frontier}
    (h : Plan.eval hash (importPlan epoch startHeight parentHeight history) = .ok frontier) :
    SourceCache epoch startHeight parentHeight history frontier ∧ SourceRoot hash epoch frontier history.root :=
  let ⟨shape, root⟩ := importPlan_sound h
  ⟨shape, rootPlan_sound root⟩

/-- Every checked local representation can be read back without a root
assumption. The supplied height context is part of the relation. -/
theorem SourceCache.importPeaks {epoch : Epoch} {startHeight parentHeight : Nat}
    {history : Historical.History} {frontier : Frontier}
    (source : SourceCache epoch startHeight parentHeight history frontier) :
    importPeaks epoch startHeight parentHeight history = .ok frontier := by
  have entries := Cache.readPeaks_complete (index := 0) (Nat.zero_le _)
    (by simpa using source.entries)
  rw [source.layout] at entries
  have exactFrontier : (⟨history.leafCount, persistentNodes history.leafCount, frontier.peaks⟩ :
      Frontier) = frontier := by
    rw [← source.persistent, ← source.leaves, ← source.nodes]
  have cap := (of_decide_eq_true source.capacity : persistentNodes history.leafCount ≤ 0xffffffff)
  simp [Zcash.Commitments.History.importPeaks, source.branch, source.branchWidth,
    Nat.ne_of_gt source.nonempty, Nat.not_lt_of_ge cap,
    Nat.not_lt_of_ge (persistentNodes_ge_leaves history.leafCount),
    source.range, source.persistent, entries, exactFrontier]

theorem importPeaks_eq_ok_iff {epoch : Epoch} {startHeight parentHeight : Nat}
    {history : Historical.History} {frontier : Frontier} :
    importPeaks epoch startHeight parentHeight history = .ok frontier ↔
      SourceCache epoch startHeight parentHeight history frontier :=
  ⟨importPeaks_sound, SourceCache.importPeaks⟩

private theorem exportHistory_spec {epoch : Epoch} {frontier : Frontier}
    {root : Hash32} {history : Historical.History}
    (h : exportHistory epoch frontier root = .ok history) :
    ∃ first, frontier.peaks.head? = some first ∧ history.root = root ∧
      SourceCache epoch first.node.firstHeight
        (first.node.firstHeight + (frontier.leafCount - 1)) history frontier := by
  unfold exportHistory at h
  simp only [Cache.guard_ok, ne_eq, Decidable.not_not] at h
  obtain ⟨branchWidth, nonempty, capacity, _, persistent, h⟩ := h
  cases heads : frontier.peaks.head? with
  | none => simp [heads] at h
  | some first =>
    cases encoded : Cache.writePeaks epoch.format first.node.firstHeight
        (peakLayout frontier.leafCount) frontier.peaks #[] with
    | error error => simp [heads, encoded] at h
    | ok entries =>
      simp only [heads, encoded, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
      subst history
      obtain ⟨wires, entriesEq, layout, sourceEntries⟩ := Cache.writePeaks_sound encoded
      have range : CacheRange first.node.firstHeight
          (first.node.firstHeight + (frontier.leafCount - 1)) frontier.leafCount := by
        unfold CacheRange
        omega
      have cap : cacheCapacity frontier.leafCount = true :=
        decide_eq_true (persistent ▸ Nat.le_of_not_gt capacity)
      refine ⟨first, rfl, rfl, rfl, branchWidth, Nat.pos_of_ne_zero nonempty, cap,
        range, persistent, rfl, rfl, layout, ?_⟩
      simpa [entriesEq] using sourceEntries

/-- Canonical export represents exactly its input frontier and preserves the
supplied root. It does not assert that the supplied root was constructed. -/
theorem exportHistory_sound {epoch : Epoch} {frontier : Frontier}
    {root : Hash32} {history : Historical.History}
    (h : exportHistory epoch frontier root = .ok history) :
    ∃ startHeight parentHeight, history.root = root ∧
      SourceCache epoch startHeight parentHeight history frontier := by
  obtain ⟨first, _, rootEq, source⟩ := exportHistory_spec h
  exact ⟨first.node.firstHeight, first.node.firstHeight + (frontier.leafCount - 1), rootEq, source⟩

/-- Export agrees with import at the selected epoch start and parent height. -/
theorem exportHistory_sound_at {epoch : Epoch} {frontier : Frontier} {root : Hash32}
    {history : Historical.History} {startHeight parentHeight : Nat}
    (h : exportHistory epoch frontier root = .ok history)
    (start : frontier.peaks.head?.map (fun peak => peak.node.firstHeight) = some startHeight)
    (range : CacheRange startHeight parentHeight frontier.leafCount) :
    history.root = root ∧ SourceCache epoch startHeight parentHeight history frontier := by
  obtain ⟨first, heads, rootEq, source⟩ := exportHistory_spec h
  rw [heads] at start
  simp only [Option.map_some, Option.some.injEq] at start
  subst startHeight
  have height : parentHeight = first.node.firstHeight + (frontier.leafCount - 1) := by
    obtain ⟨lower, leaves⟩ := range
    omega
  exact ⟨rootEq, height.symm ▸ source⟩

theorem importPeaks_exportHistory {epoch : Epoch} {frontier : Frontier} {root : Hash32}
    {history : Historical.History} {startHeight parentHeight : Nat}
    (h : exportHistory epoch frontier root = .ok history)
    (start : frontier.peaks.head?.map (fun peak => peak.node.firstHeight) = some startHeight)
    (range : CacheRange startHeight parentHeight frontier.leafCount) :
    importPeaks epoch startHeight parentHeight history = .ok frontier :=
  (exportHistory_sound_at h start range).2.importPeaks

/-- A locally valid cache has a unique canonical export when written at its
original epoch start with its claimed root. -/
theorem SourceCache.exportHistory {epoch : Epoch} {frontier : Frontier}
    {history : Historical.History} {startHeight parentHeight : Nat}
    (source : SourceCache epoch startHeight parentHeight history frontier) :
    exportHistory epoch frontier history.root = .ok history := by
  cases heads : frontier.peaks.head? with
  | none =>
    have empty : peakLayout history.leafCount = [] := by
      rw [← source.layout, List.head?_eq_none_iff.mp heads, List.map_nil]
    have count := (peakLayout_decomposition history.leafCount).2
    simp [empty, levelWeight] at count
    exact (Nat.ne_of_gt source.nonempty count.symm).elim
  | some first =>
    have start := source.firstHeight heads
    subst startHeight
    have writes := Cache.writePeaks_complete source.entries #[]
    rw [source.layout] at writes
    have persistent : frontier.nodeCount = persistentNodes frontier.leafCount := by
      rw [source.leaves, source.nodes, source.persistent]
    have result : (⟨epoch.branch.toNat, history.leafCount, persistentNodes history.leafCount,
        history.root, history.peaks⟩ : Historical.History) = history := by
      rw [← source.branch, ← source.persistent]
    have cap := (of_decide_eq_true source.capacity : persistentNodes history.leafCount ≤ 0xffffffff)
    simp [Zcash.Commitments.History.exportHistory, source.branchWidth, Nat.ne_of_gt source.nonempty,
      Nat.not_lt_of_ge cap, Nat.not_lt_of_ge (persistentNodes_ge_leaves history.leafCount),
      persistent, heads, source.leaves, writes, result]

theorem exportHistory_importPeaks {epoch : Epoch} {startHeight parentHeight : Nat}
    {history : Historical.History} {frontier : Frontier}
    (h : importPeaks epoch startHeight parentHeight history = .ok frontier) :
    exportHistory epoch frontier history.root = .ok history :=
  (importPeaks_sound h).exportHistory

/-- Local representation determines a unique typed frontier; differing caller
height arguments cannot change the decoded nodes of an accepted cache. -/
theorem SourceCache.frontier_unique {epoch : Epoch} {history : Historical.History}
    {start₁ end₁ start₂ end₂ : Nat} {frontier₁ frontier₂ : Frontier}
    (left : SourceCache epoch start₁ end₁ history frontier₁)
    (right : SourceCache epoch start₂ end₂ history frontier₂) :
    frontier₁ = frontier₂ := by
  have leaves := left.leaves.trans right.leaves.symm
  have nodes := left.nodes.trans right.nodes.symm
  have peaks := Cache.sourcePeaks_unique left.entries right.entries (left.layout.trans right.layout.symm)
  cases frontier₁; cases frontier₂; simp_all

/-- A successful import of the actual exported cache returns that frontier,
without having to reprove the height checks as assumptions. -/
theorem importPeaks_eq_of_exportHistory {epoch : Epoch} {frontier decoded : Frontier}
    {root : Hash32} {history : Historical.History} {startHeight parentHeight : Nat}
    (exported : exportHistory epoch frontier root = .ok history)
    (imported : importPeaks epoch startHeight parentHeight history = .ok decoded) :
    decoded = frontier := by
  obtain ⟨_, _, _, source⟩ := exportHistory_sound exported
  exact (importPeaks_sound imported).frontier_unique source

end Zcash.Commitments.History
