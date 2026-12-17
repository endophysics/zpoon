module

public import Zcash.Encoding.Fields.LocalityProofs
public import Zcash.Encoding.Words.Proofs
public import Zcash.Transaction.Envelope.Exec
public import Zcash.Transaction.VersionWord.Proofs

@[expose] public section

namespace Zcash.Transaction.Envelope

open Zcash.Encoding.Fields
open Zcash.Encoding.Words

attribute [local simp] bind pure Except.bind Except.pure

/-- The conditional reader exactly implements the independent group grammar. -/
theorem readGroup_iff (flag : Bool) (cursor : Cursor) (groupId : Option UInt32) (next : Cursor) :
    readGroup flag cursor = .ok (groupId, next) ↔ GroupWireSpec cursor flag groupId next := by
  cases flag with
  | false => cases groupId <;> simp [readGroup, GroupWireSpec, eq_comm]
  | true =>
    cases decoded : readUInt32 cursor with
    | error error =>
      cases groupId <;> simp [readGroup, GroupWireSpec, ← readUInt32_iff, decoded]
    | ok result =>
      rcases result with ⟨group, after⟩
      cases groupId <;> simp [readGroup, GroupWireSpec, ← readUInt32_iff, decoded]

/-- Prefix reader soundness and completeness, including both retained values. -/
theorem read_iff (cursor : Cursor) (view : View) (next : Cursor) :
    read cursor = .ok (view, next) ↔ ViewWireSpec cursor view next := by
  constructor
  · intro decoded
    cases wordRead : VersionWord.read cursor with
    | error error => simp [read, wordRead, Except.mapError] at decoded
    | ok result =>
      obtain ⟨word, afterWord⟩ := result
      cases groupRead : readGroup word.overwintered afterWord with
      | error error => simp [read, wordRead, groupRead, Except.mapError] at decoded
      | ok result =>
        obtain ⟨group, afterGroup⟩ := result
        have same : (⟨⟨cursor.position, afterGroup.position⟩, ⟨word, group⟩⟩, afterGroup) =
            (view, next) := by
          simpa [read, wordRead, groupRead, Except.mapError] using decoded
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj same.symm
        exact ⟨rfl, rfl, afterWord, (VersionWord.read_iff _ _ _).mp wordRead,
          (readGroup_iff _ _ _ _).mp groupRead⟩
  · rintro ⟨start, stop, afterWord, word, group⟩
    have wordRead := (VersionWord.read_iff _ _ _).mpr word
    have groupRead := (readGroup_iff _ _ _ _).mpr group
    rcases view with ⟨⟨left, right⟩, value⟩
    rcases value with ⟨version, groupId⟩
    change left = cursor.position at start
    change right = next.position at stop
    subst left
    subst right
    simp [read, Except.mapError, wordRead, groupRead]

theorem readExact_iff (cursor : Cursor) (view : View) :
    readExact cursor = .ok view ↔ ∃ next, ViewWireSpec cursor view next ∧ next.position = cursor.limit := by
  constructor
  · intro decoded
    cases parsed : read cursor with
    | error error => simp [readExact, parsed] at decoded
    | ok result =>
      obtain ⟨found, next⟩ := result
      by_cases endEq : next.position = cursor.limit
      · have same : found = view := by simpa [readExact, parsed, endEq] using decoded
        subst found
        exact ⟨next, (read_iff _ _ _).mp parsed, endEq⟩
      · simp [readExact, parsed, endEq, throw, throwThe, MonadExceptOf.throw] at decoded
  · rintro ⟨next, wire, endEq⟩
    simp [readExact, (read_iff _ _ _).mpr wire, endEq]

theorem GroupWireSpec.consumes {cursor next : Cursor} {flag : Bool} {group : Option UInt32}
    (wire : GroupWireSpec cursor flag group next) (valid : cursor.Valid) :
    cursor.Consumes next (if flag then 4 else 0) := by
  cases flag <;> cases group <;> simp [GroupWireSpec] at wire ⊢
  · subst next
    exact ⟨valid, by simp [Cursor.advance], valid.1⟩
  · obtain ⟨_, spec, _⟩ := wire
    exact spec.1

theorem ViewWireSpec.version_binding {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) : ∃ afterWord, VersionWord.WireSpec cursor view.value.version afterWord := by
  obtain ⟨_, _, afterWord, word, _⟩ := wire
  exact ⟨afterWord, word⟩

/-- Exactly four bytes when unflagged, eight when flagged, regardless of the group value. -/
theorem ViewWireSpec.consumes {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) :
    cursor.Consumes next (4 + if view.value.version.overwintered then 4 else 0) := by
  obtain ⟨_, _, afterWord, word, group⟩ := wire
  exact word.1.1.compose (group.consumes (Cursor.Consumes.valid word.1.1))

theorem ViewWireSpec.advances {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) :
    cursor.AdvancesAtLeast next (4 + if view.value.version.overwintered then 4 else 0) :=
  wire.consumes.advances

theorem ViewWireSpec.wellFormed {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) : view.value.WellFormed := by
  obtain ⟨_, _, _, _, group⟩ := wire
  unfold Value.WellFormed
  cases flag : view.value.version.overwintered <;> cases present : view.value.groupId <;>
    simp [GroupWireSpec, flag, present] at group ⊢

theorem ViewWireSpec.span_length {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) :
    view.span.length = if view.value.version.overwintered then 8 else 4 := by
  have endEq := wire.consumes.position_eq
  unfold Span.length
  rw [wire.1, wire.2.1, endEq]
  cases view.value.version.overwintered <;> simp

/-- The retained group word, if present, is exactly the source value following the version. -/
theorem ViewWireSpec.group_binding {cursor next : Cursor} {view : View} {group : UInt32}
    (wire : ViewWireSpec cursor view next) (present : view.value.groupId = some group) :
    view.groupSpan = some ⟨cursor.position + 4, next.position⟩ ∧
      next.position = cursor.position + 8 ∧
      group.toNat = littleEndianValue cursor.bytes (cursor.position + 4) 4 := by
  have flagged := wire.wellFormed
  have flag : view.value.version.overwintered = true := by
    simpa only [Value.WellFormed, present, Option.isSome_some] using flagged.symm
  obtain ⟨start, stop, afterWord, word, field⟩ := wire
  have groupWire : UInt32WireSpec afterWord group next := by
    simpa only [GroupWireSpec, present, flag] using field
  have wordEnd := word.1.1.position_eq
  have groupEnd := (groupWire.raw_eq_toNat.choose_spec.1).1.position_eq
  exact ⟨by simp [View.groupSpan, present, start, stop], by omega,
    by simpa [wordEnd, word.1.1.bytes_eq] using groupWire.source_value⟩

/-- The same coordinates and retained values hold in any agreeing bounded source. -/
theorem ViewWireSpec.replace_source {cursor next replacement : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) (frame : cursor.Replacement next replacement) :
    ViewWireSpec replacement view { replacement with position := next.position } := by
  obtain ⟨start, stop, afterWord, word, group⟩ := wire
  have consumed := group.consumes (Cursor.Consumes.valid word.1.1)
  obtain ⟨wordFrame, groupFrame⟩ := frame.split word.1.1.advances consumed.advances.position_le
  refine ⟨start.trans frame.start_eq.symm, stop, _, ⟨word.1.replace_source wordFrame, word.2⟩, ?_⟩
  cases flag : view.value.version.overwintered <;> cases present : view.value.groupId <;>
    simp [GroupWireSpec, flag, present] at group ⊢
  · rw [group]
  · exact UInt32WireSpec.replace_source group groupFrame

theorem append_prefix (leading : ByteArray) (value : Value) :
    append leading value = leading ++ append ByteArray.empty value := by
  cases present : value.groupId with
  | none => simpa [append, present] using VersionWord.append_prefix leading value.version
  | some group =>
    simp only [append, present]
    rw [appendUInt32_prefix (VersionWord.append leading _), VersionWord.append_prefix leading,
      appendUInt32_prefix (VersionWord.append ByteArray.empty _), ByteArray.append_assoc]

/-- Reconstruct exactly the envelope, retaining even an unknown or zero group. -/
theorem ViewWireSpec.append_reconstruct {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) :
    append ByteArray.empty view.value = cursor.bytes.extract cursor.position next.position := by
  obtain ⟨_, _, afterWord, word, group⟩ := wire
  have wordBytes := VersionWord.append_reconstruct _ _ _ word
  have groupConsumption := group.consumes (Cursor.Consumes.valid word.1.1)
  cases flag : view.value.version.overwintered <;> cases present : view.value.groupId <;>
    simp [GroupWireSpec, flag, present] at group
  · simpa [append, present, group] using wordBytes
  · simp only [append, present]
    rw [appendUInt32_prefix, wordBytes, appendUInt32_extract_of_spec group, word.1.1.bytes_eq]
    exact (ByteArray.extract_eq_extract_append_extract afterWord.position
      word.1.1.advances.position_le groupConsumption.advances.position_le).symm

/-- An arbitrary accumulator and suffix do not affect the grammatical written envelope. -/
theorem wireSpec_append_with_suffix (leading suffix : ByteArray) (value : Value)
    (valid : value.WellFormed) :
    let written := append leading value
    let bytes := written ++ suffix
    WireSpec ⟨bytes, leading.size, bytes.size⟩ value ⟨bytes, written.size, bytes.size⟩ := by
  unfold Value.WellFormed at valid
  cases present : value.groupId with
  | none =>
    let wordBytes := VersionWord.append leading value.version
    have flag : value.version.overwintered = false := by
      simpa only [present, Option.isSome_none] using valid.symm
    have word := appendLE_spec_with_suffix leading 4 value.version.original.toNat suffix
      (VersionWord.original_in_LE_range value.version)
    change WireSpec ⟨append leading value ++ suffix, _, _⟩ value ⟨_, _, _⟩
    simp only [append, present]
    refine ⟨⟨⟨leading.size, wordBytes.size⟩, value⟩,
      ⟨rfl, rfl, ⟨wordBytes ++ suffix, wordBytes.size, (wordBytes ++ suffix).size⟩,
        ⟨?_, VersionWord.split_exact value.version⟩, ?_⟩, rfl⟩
    · simpa only [wordBytes, VersionWord.append, appendLE_size, ByteArray.size_append] using word
    · simp only [GroupWireSpec, flag, present]
      rfl
  | some group =>
    let wordBytes := VersionWord.append leading value.version
    let written := appendUInt32 wordBytes group
    let bytes := written ++ suffix
    have flag : value.version.overwintered = true := by
      simpa only [present, Option.isSome_some] using valid.symm
    have word := appendLE_spec_with_suffix leading 4 value.version.original.toNat
      (appendUInt32 ByteArray.empty group ++ suffix) (VersionWord.original_in_LE_range value.version)
    have same : wordBytes ++ (appendUInt32 ByteArray.empty group ++ suffix) = bytes := by
      rw [← ByteArray.append_assoc]
      exact congrArg (· ++ suffix) (appendUInt32_prefix wordBytes group).symm
    change WireSpec ⟨append leading value ++ suffix, _, _⟩ value ⟨_, _, _⟩
    simp only [append, present]
    refine ⟨⟨⟨leading.size, written.size⟩, value⟩,
      ⟨rfl, rfl, ⟨bytes, wordBytes.size, bytes.size⟩, ⟨?_, VersionWord.split_exact value.version⟩, ?_⟩,
      rfl⟩
    · change LESpec 4 ⟨bytes, leading.size, bytes.size⟩ value.version.original.toNat
        ⟨bytes, wordBytes.size, bytes.size⟩
      rw [← same]
      simpa only [wordBytes, VersionWord.append, appendLE_size, ByteArray.size_append] using word
    · simpa only [GroupWireSpec, flag, present] using appendUInt32_spec_with_suffix wordBytes group suffix

theorem encode_reconstruct {cursor next : Cursor} {view : View} (wire : ViewWireSpec cursor view next) :
    encode view.value = some (view.span.extract cursor.bytes) := by
  simp [encode, wire.wellFormed, Span.extract, wire.1, wire.2.1, wire.append_reconstruct]

/-- Every checked envelope can be read back exactly, without requiring body
support for its retained word or group. -/
theorem readExact_of_encode {value : Value} {bytes : ByteArray} (encoded : encode value = some bytes) :
    ∃ view, readExact ⟨bytes, 0, bytes.size⟩ = .ok view ∧ view.value = value := by
  by_cases valid : value.WellFormed
  · have same : append ByteArray.empty value = bytes := by simpa [encode, valid] using encoded
    subst bytes
    obtain ⟨view, wire, materialized⟩ := wireSpec_append_with_suffix ByteArray.empty ByteArray.empty value valid
    let bytes := append ByteArray.empty value
    refine ⟨view, (readExact_iff _ _).mpr ⟨⟨bytes, bytes.size, bytes.size⟩, ?_, rfl⟩, materialized⟩
    simpa only [ByteArray.append_empty, ByteArray.size_empty] using wire
  · simp [encode, valid] at encoded

/-- Changing only surrounding bytes and the enclosing limit preserves the
decoded envelope and its exact endpoint. -/
theorem read_locality {cursor next replacement : Cursor} {view : View}
    (decoded : read cursor = .ok (view, next)) (frame : cursor.Replacement next replacement) :
    read replacement = .ok (view, { replacement with position := next.position }) :=
  (read_iff _ _ _).mpr (((read_iff _ _ _).mp decoded).replace_source frame)

/-- This selector has no transaction-expiry or network-context premise. -/
theorem selectsV3_iff (version : VersionWord.Word) (groupId : UInt32) :
    selectsV3 version groupId = true ↔ SelectsV3 version groupId := by
  simp [selectsV3, SelectsV3, and_assoc]

theorem SelectsV3.sourceEffective {version : VersionWord.Word} {groupId : UInt32}
    (selected : SelectsV3 version groupId) : VersionWord.SourceEffective version 3 := by
  rw [VersionWord.sourceEffective_iff, VersionWord.effectiveVersion]
  simp [selected.1, selected.2.1]

theorem historicalFormat_iff (version : VersionWord.Word) (groupId : UInt32) (expiry : Nat) :
    Historical.Format.overwinteredV3.acceptsVersion (Int.ofNat version.raw) version.overwintered
      groupId.toNat expiry = true ↔ SelectsV3 version groupId := by
  have groupEq : groupId.toNat = 0x03c48270 ↔ groupId = 0x03c48270 := by
    constructor
    · exact fun h => UInt32.toNat.inj h
    · intro h
      rw [h]
      decide
  simp [Historical.Format.acceptsVersion, SelectsV3, groupEq, and_assoc]
  omega

end Zcash.Transaction.Envelope
