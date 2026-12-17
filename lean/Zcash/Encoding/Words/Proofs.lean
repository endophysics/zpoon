module

public import Zcash.Encoding.Words.Exec
public import Zcash.Encoding.Fields.LocalityProofs

@[expose] public section

namespace Zcash.Encoding.Words

open Zcash.Encoding.Fields Zcash.Types

attribute [local simp] bind pure Functor.map Except.bind Except.map Except.pure

/-- The four-byte `UInt32` reader is equivalent to its independent raw-field relation. -/
theorem readUInt32_iff (cursor : Cursor) (value : UInt32) (next : Cursor) :
    readUInt32 cursor = .ok (value, next) ↔ UInt32WireSpec cursor value next := by
  constructor
  · intro decoded
    cases field : readLE 4 cursor with
    | error error =>
        simp [readUInt32, field] at decoded
    | ok result =>
        rcases result with ⟨raw, afterField⟩
        have same : (UInt32.ofNat raw, afterField) = (value, next) := by
          simpa [readUInt32, field] using decoded
        obtain ⟨valueEq, nextEq⟩ := Prod.mk.inj same
        subst value
        subst next
        exact ⟨raw, (readLE_iff 4 cursor raw afterField).mp field, rfl⟩
  · rintro ⟨raw, specified, valueEq⟩
    subst value
    have decoded : readLE 4 cursor = .ok (raw, next) :=
      (readLE_iff 4 cursor raw next).mpr specified
    simp [readUInt32, decoded]

/-- The 32-byte identity reader is equivalent to the direct numeric wire relation. -/
theorem readHash32_iff (cursor : Cursor) (hash : Hash32) (next : Cursor) :
    readHash32 cursor = .ok (hash, next) ↔ Hash32WireSpec cursor hash next := by
  constructor
  · intro decoded
    cases field : readLE 32 cursor with
    | error error =>
        simp [readHash32, field] at decoded
    | ok result =>
        rcases result with ⟨raw, afterField⟩
        have same : (BitVec.ofNat 256 raw, afterField) = (hash, next) := by
          simpa [readHash32, field] using decoded
        obtain ⟨hashEq, nextEq⟩ := Prod.mk.inj same
        subst hash
        subst next
        exact ⟨raw, (readLE_iff 32 cursor raw afterField).mp field, rfl⟩
  · rintro ⟨raw, specified, hashEq⟩
    subst hash
    have decoded : readLE 32 cursor = .ok (raw, next) :=
      (readLE_iff 32 cursor raw next).mpr specified
    simp [readHash32, decoded]

/-- A `UInt32` raw-field relation retains its direct numeric word without modulo
reduction. -/
theorem UInt32WireSpec.raw_eq_toNat {cursor : Cursor} {value : UInt32} {next : Cursor}
    (specified : UInt32WireSpec cursor value next) :
    ∃ raw, LESpec 4 cursor raw next ∧ value.toNat = raw := by
  rcases specified with ⟨raw, rawSpec, valueEq⟩
  subst value
  refine ⟨raw, rawSpec, ?_⟩
  apply UInt32.toNat_ofNat_of_lt
  have bounded := LESpec_value_range rawSpec
  change raw < 256 ^ 4
  exact bounded

/-- A 32-byte identity relation retains the direct little-endian numeric word. -/
theorem Hash32WireSpec.raw_eq_toNat {cursor : Cursor} {hash : Hash32} {next : Cursor}
    (specified : Hash32WireSpec cursor hash next) :
    ∃ raw, LESpec 32 cursor raw next ∧ hash.toNat = raw := by
  rcases specified with ⟨raw, rawSpec, hashEq⟩
  subst hash
  refine ⟨raw, rawSpec, ?_⟩
  rw [BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have bounded := LESpec_value_range rawSpec
  change raw < 256 ^ 32
  exact bounded

/-- A parsed `Hash32` denotes exactly the little-endian numeric value of its
32 source bytes, independently of display-hex formatting. -/
theorem Hash32WireSpec.source_value {cursor : Cursor} {hash : Hash32} {next : Cursor}
    (specified : Hash32WireSpec cursor hash next) :
    hash.toNat = littleEndianValue cursor.bytes cursor.position 32 := by
  rcases Hash32WireSpec.raw_eq_toNat specified with ⟨raw, rawSpec, hashRaw⟩
  rw [hashRaw]
  exact rawSpec.2

/-- The exact consumed identity bytes are the canonical 32-byte little-endian
encoding of the retained `Hash32` numeric value. -/
theorem Hash32WireSpec.source_extract_eq_appendLE {cursor : Cursor} {hash : Hash32} {next : Cursor}
    (specified : Hash32WireSpec cursor hash next) :
    cursor.bytes.extract cursor.position next.position = appendLE ByteArray.empty 32 hash.toNat := by
  rcases Hash32WireSpec.raw_eq_toNat specified with ⟨raw, rawSpec, hashRaw⟩
  rw [hashRaw]
  exact appendLE_extract_of_spec rawSpec

/-- The existing canonical `Hash32` wire representation is exactly this identity's
consumed source slice. Conventional display hex is not involved. -/
theorem Hash32WireSpec.source_extract_eq_toWireBytes {cursor : Cursor} {hash : Hash32}
    {next : Cursor} (specified : Hash32WireSpec cursor hash next) :
    cursor.bytes.extract cursor.position next.position = hash.toWireBytes := by
  rw [Hash32.toWireBytes, Hash32.appendWireBytes,
    show ByteArray.emptyWithCapacity 32 = ByteArray.empty from rfl]
  exact Hash32WireSpec.source_extract_eq_appendLE specified

/-- A parsed `UInt32` denotes exactly the little-endian numeric value of its
four source bytes, without truncation or host-word normalization. -/
theorem UInt32WireSpec.source_value {cursor : Cursor} {value : UInt32} {next : Cursor}
    (specified : UInt32WireSpec cursor value next) :
    value.toNat = littleEndianValue cursor.bytes cursor.position 4 := by
  rcases UInt32WireSpec.raw_eq_toNat specified with ⟨raw, rawSpec, valueRaw⟩
  rw [valueRaw]
  exact rawSpec.2

/-- Re-encoding a specified four-byte unsigned field recovers precisely its
consumed source range. -/
theorem appendUInt32_extract_of_spec {cursor : Cursor} {value : UInt32} {next : Cursor}
    (specified : UInt32WireSpec cursor value next) :
    appendUInt32 ByteArray.empty value = cursor.bytes.extract cursor.position next.position := by
  rcases UInt32WireSpec.raw_eq_toNat specified with ⟨raw, rawSpec, valueRaw⟩
  change appendLE ByteArray.empty 4 value.toNat =
    cursor.bytes.extract cursor.position next.position
  rw [valueRaw]
  exact (appendLE_extract_of_spec rawSpec).symm

/-- Appending a `UInt32` preserves the supplied output prefix. -/
theorem appendUInt32_prefix (out : ByteArray) (value : UInt32) :
    appendUInt32 out value = out ++ appendUInt32 ByteArray.empty value :=
  appendLE_prefix out 4 value.toNat

/-- Hash wire appending preserves its supplied byte prefix. -/
theorem appendHash32_prefix (out : ByteArray) (hash : Hash32) :
    Hash32.appendWireBytes out hash =
      out ++ Hash32.appendWireBytes ByteArray.empty hash := by
  exact appendLE_prefix out 32 hash.toNat

/-- The four-byte word relation transports without interpreting its contents again. -/
theorem UInt32WireSpec.replace_source {cursor next replacement : Cursor} {word : UInt32}
    (source : UInt32WireSpec cursor word next) (frame : cursor.Replacement next replacement) :
    UInt32WireSpec replacement word { replacement with position := next.position } := by
  obtain ⟨raw, relation, eq⟩ := source
  exact ⟨raw, relation.replace_source frame, eq⟩

/-- The 32-byte identity relation transports at fixed coordinates. -/
theorem Hash32WireSpec.replace_source {cursor next replacement : Cursor} {hash : Hash32}
    (source : Hash32WireSpec cursor hash next) (frame : cursor.Replacement next replacement) :
    Hash32WireSpec replacement hash { replacement with position := next.position } := by
  obtain ⟨raw, relation, eq⟩ := source
  exact ⟨raw, relation.replace_source frame, eq⟩

/-- A word appended between arbitrary prefix and suffix satisfies its own grammar. -/
theorem appendUInt32_spec_with_suffix (out : ByteArray) (value : UInt32) (suffix : ByteArray) :
    let written := appendUInt32 out value
    let bytes := written ++ suffix
    UInt32WireSpec ⟨bytes, out.size, bytes.size⟩ value ⟨bytes, written.size, bytes.size⟩ := by
  refine ⟨value.toNat, ?_, UInt32.ofNat_toNat.symm⟩
  simpa [appendUInt32, ByteArray.size_append, appendLE_size] using
    appendLE_spec_with_suffix out 4 value.toNat suffix value.toNat_lt_size

end Zcash.Encoding.Words

/-! Fixed-width Hash32 conversion laws use the byte grammar above. -/

namespace Zcash.Types.Hash32

open Zcash.Encoding.Fields

@[simp] theorem toWireBytes_size (hash : Hash32) : hash.toWireBytes.size = 32 := by
  change (appendLE ByteArray.empty 32 hash.toNat).size = 32
  simpa using appendLE_size ByteArray.empty 32 hash.toNat

/-- Appending to an existing buffer has the same wire meaning as concatenating
the separately encoded hash. -/
theorem appendWireBytes_eq (out : ByteArray) (hash : Hash32) :
    appendWireBytes out hash = out ++ hash.toWireBytes := by
  exact appendLE_prefix out 32 hash.toNat

@[simp] theorem ofWireBytes32_toWireBytes (hash : Hash32) :
    ofWireBytes32 hash.toWireBytes (toWireBytes_size hash) = hash := by
  unfold ofWireBytes32 toWireBytes appendWireBytes
  rw [show (0 : Nat) = (ByteArray.emptyWithCapacity 32).size from rfl, appendLE_value]
  change BitVec.ofNat 256 (hash.toNat % 2 ^ 256) = hash
  apply BitVec.eq_of_toNat_eq
  rw [Nat.mod_eq_of_lt hash.isLt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hash.isLt]

@[simp] theorem ofWireBytes_toWireBytes (hash : Hash32) :
    ofWireBytes hash.toWireBytes = some hash := by
  simp [ofWireBytes, toWireBytes_size]

theorem toWireBytes_ofWireBytes32 (bytes : ByteArray) (width : bytes.size = 32) :
    (ofWireBytes32 bytes width).toWireBytes = bytes := by
  have range := littleEndianValue_in_range bytes 0 32
  have bits : (ofWireBytes32 bytes width).toNat = littleEndianValue bytes 0 32 := by
    rw [ofWireBytes32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    exact range
  have source : LESpec 32 ⟨bytes, 0, bytes.size⟩
      (littleEndianValue bytes 0 32) ⟨bytes, 32, bytes.size⟩ :=
    ⟨⟨⟨Nat.zero_le _, Nat.le_refl _⟩, rfl, by simp [width]⟩, rfl⟩
  have exactBytes := appendLE_extract_of_spec source
  change appendLE ByteArray.empty 32 (ofWireBytes32 bytes width).toNat = bytes
  rw [bits]
  simpa [← width] using exactBytes.symm

theorem toWireBytes_ofWireBytes {bytes : ByteArray} {hash : Hash32}
    (decoded : ofWireBytes bytes = some hash) : hash.toWireBytes = bytes := by
  unfold ofWireBytes at decoded
  split at decoded
  · rename_i width
    rw [← Option.some.inj decoded]
    exact toWireBytes_ofWireBytes32 bytes width
  · cases decoded

end Zcash.Types.Hash32
