module

public import Lean.Elab.Tactic.Omega
public import Zcash.Encoding.Fields.Proofs
public import Zcash.Transaction.VersionWord.Exec

@[expose] public section

namespace Zcash.Transaction.VersionWord

open Zcash.Encoding

attribute [local simp] bind pure Except.bind Except.pure

/-- A retained `UInt32` always denotes a four-byte source value. -/
theorem original_lt_wordSize (word : Word) : word.original.toNat < wordSize := by
  simpa [wordSize, UInt32.size] using word.original.toNat_lt_size

/-- The lower source field is in the historical lower-31-bit domain. -/
theorem raw_lt_overwinterFlag (word : Word) : word.raw < overwinterFlag := by
  unfold Word.raw
  exact Nat.mod_lt _ (by decide)

/-- `Split` is a transparent independent record of the two source interpretations. -/
theorem split_exact (word : Word) : word.Split := ⟨rfl, rfl⟩

/-- The source word is recovered exactly from its lower-31-bit field and high bit. -/
theorem original_eq_raw_add_flag (word : Word) :
    word.original.toNat = word.raw + if word.overwintered then overwinterFlag else 0 := by
  have bound : word.original.toNat < 4_294_967_296 := original_lt_wordSize word
  unfold Word.raw Word.overwintered overwinterFlag
  by_cases flagged : 2_147_483_648 ≤ word.original.toNat <;> simp [flagged] <;> omega

/-- Splitting then rebuilding a word is lossless. -/
theorem fromSplit_reconstruct (word : Word) :
    Word.fromSplit word.raw word.overwintered = word := by
  unfold Word.fromSplit
  rw [← original_eq_raw_add_flag word, UInt32.ofNat_toNat]

/-- Rebuilding a bounded lower source field preserves that field. -/
theorem fromSplit_raw (raw : Nat) (overwintered : Bool) (bounded : raw < overwinterFlag) :
    (Word.fromSplit raw overwintered).raw = raw := by
  change (UInt32.ofNat (raw + if overwintered then overwinterFlag else 0)).toNat %
    overwinterFlag = raw
  have wordBound : raw + (if overwintered then overwinterFlag else 0) < UInt32.size := by
    cases overwintered <;> simp [UInt32.size, overwinterFlag] at * <;> omega
  rw [UInt32.toNat_ofNat_of_lt' wordBound]
  cases overwintered <;> simp [overwinterFlag] at * <;> omega

/-- Rebuilding a bounded lower source field preserves its high-bit interpretation. -/
theorem fromSplit_overwintered (raw : Nat) (overwintered : Bool) (bounded : raw < overwinterFlag) :
    (Word.fromSplit raw overwintered).overwintered = overwintered := by
  change decide (overwinterFlag ≤
    (UInt32.ofNat (raw + if overwintered then overwinterFlag else 0)).toNat) = overwintered
  have wordBound : raw + (if overwintered then overwinterFlag else 0) < UInt32.size := by
    cases overwintered <;> simp [UInt32.size, overwinterFlag] at * <;> omega
  rw [UInt32.toNat_ofNat_of_lt' wordBound]
  cases overwintered <;> simp [overwinterFlag] at * <;> omega

private theorem le4_value_lt_wordSize (cursor : Fields.Cursor) (value : Nat) (next : Fields.Cursor)
    (specified : Fields.LESpec 4 cursor value next) : value < wordSize := by
  have bounded := Fields.LESpec_value_range specified
  simpa [Fields.LEValueInRange, wordSize] using bounded

private theorem fromNat_toNat (value : Nat) (bounded : value < wordSize) :
    (Word.fromNat value).original.toNat = value := by
  unfold Word.fromNat
  apply UInt32.toNat_ofNat_of_lt
  simpa [wordSize, UInt32.size] using bounded

/-- The executable reader succeeds exactly on the independent bounded wire relation. -/
theorem read_iff (cursor : Fields.Cursor) (word : Word) (next : Fields.Cursor) :
    read cursor = .ok (word, next) ↔ WireSpec cursor word next := by
  constructor
  · intro decoded
    unfold read at decoded
    cases scalar : Fields.readLE 4 cursor with
    | error error =>
        simp [scalar] at decoded
    | ok result =>
        rcases result with ⟨value, after⟩
        have output : (Word.fromNat value, after) = (word, next) := by
          simpa [scalar] using decoded
        obtain ⟨sameWord, sameNext⟩ := Prod.mk.inj output
        subst word
        subst next
        have specified : Fields.LESpec 4 cursor value after :=
          (Fields.readLE_iff 4 cursor value after).mp scalar
        have bounded := le4_value_lt_wordSize cursor value after specified
        have sourceValue : (Word.fromNat value).original.toNat = value :=
          fromNat_toNat value bounded
        refine ⟨?_, split_exact _⟩
        rw [sourceValue]
        exact specified
  · rintro ⟨specified, _⟩
    have scalar : Fields.readLE 4 cursor = .ok (word.original.toNat, next) :=
      (Fields.readLE_iff 4 cursor word.original.toNat next).mpr specified
    have reconstructed : Word.fromNat word.original.toNat = word := by
      cases word
      simp [Word.fromNat]
    simp [read, scalar, reconstructed]

/-- The retained original word fits the scalar four-byte encoding domain. -/
theorem original_in_LE_range (word : Word) :
    Fields.LEValueInRange 4 word.original.toNat := by
  simpa [Fields.LEValueInRange, wordSize] using original_lt_wordSize word

/-- Appending a version word preserves every byte of its supplied prefix. -/
theorem append_prefix (out : ByteArray) (word : Word) :
    append out word = out ++ append ByteArray.empty word := by
  exact Fields.appendLE_prefix out 4 word.original.toNat

/-- Appending a word after any prefix makes it readable at the new four-byte
range, without interpreting or modifying the prefix. -/
theorem read_append (out : ByteArray) (word : Word) :
    let encoded := append out word
    read ⟨encoded, out.size, encoded.size⟩ = .ok (word, ⟨encoded, out.size + 4, encoded.size⟩) := by
  dsimp
  apply (read_iff _ _ _).2
  exact ⟨Fields.appendLE_spec out 4 word.original.toNat (original_in_LE_range word), split_exact word⟩

/-- A specified source field reconstructs exactly to the canonical original bytes. -/
theorem source_extract_eq_append (cursor : Fields.Cursor) (word : Word) (next : Fields.Cursor)
    (specified : WireSpec cursor word next) :
    cursor.bytes.extract cursor.position next.position = append ByteArray.empty word := by
  change cursor.bytes.extract cursor.position next.position =
    Fields.appendLE ByteArray.empty 4 word.original.toNat
  exact Fields.appendLE_extract_of_spec specified.1

/-- Re-encoding a specified source word reproduces its exact original byte range. -/
theorem append_reconstruct (cursor : Fields.Cursor) (word : Word) (next : Fields.Cursor)
    (specified : WireSpec cursor word next) :
    append ByteArray.empty word = cursor.bytes.extract cursor.position next.position :=
  (source_extract_eq_append cursor word next specified).symm

/-- A successful read re-encodes to exactly the bytes it consumed. -/
theorem read_append_reconstruct (cursor : Fields.Cursor) (word : Word) (next : Fields.Cursor)
    (decoded : read cursor = .ok (word, next)) :
    append ByteArray.empty word = cursor.bytes.extract cursor.position next.position :=
  append_reconstruct cursor word next ((read_iff cursor word next).mp decoded)

/-- A version-word wire relation consumes exactly its four-byte bounded source range. -/
theorem wire_consumes (cursor : Fields.Cursor) (word : Word) (next : Fields.Cursor)
    (specified : WireSpec cursor word next) : cursor.Consumes next 4 :=
  specified.1.1

/-- The endpoint of a version-word source range is its start plus four bytes. -/
theorem wire_endpoint (cursor : Fields.Cursor) (word : Word) (next : Fields.Cursor)
    (specified : WireSpec cursor word next) :
    next.position = cursor.position + 4 := by
  exact specified.1.1.position_eq

/-- The retained original word is the independent little-endian value of its source range. -/
theorem wire_original_value (cursor : Fields.Cursor) (word : Word) (next : Fields.Cursor)
    (specified : WireSpec cursor word next) :
    word.original.toNat = Fields.littleEndianValue cursor.bytes cursor.position 4 :=
  specified.1.2

/-- Successful reads consume exactly the four-byte bounded source range. -/
theorem read_consumes (cursor : Fields.Cursor) (word : Word) (next : Fields.Cursor)
    (decoded : read cursor = .ok (word, next)) : cursor.Consumes next 4 :=
  wire_consumes cursor word next ((read_iff cursor word next).mp decoded)

/-- Successful reads retain both raw source interpretations, not an effective layout. -/
theorem read_split (cursor : Fields.Cursor) (word : Word) (next : Fields.Cursor)
    (decoded : read cursor = .ok (word, next)) : Word.Split word :=
  (read_iff cursor word next).mp decoded |>.2

/-- A parsed raw source field satisfies the historical source-domain predicate. -/
theorem sourceField (word : Word) : SourceField word := by
  exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (raw_lt_overwinterFlag word)⟩

/-- The retained flag and raw field determine exactly the historical effective layout. -/
theorem sourceEffective_iff (word : Word) (effective : Int) :
    SourceEffective word effective ↔ effective = effectiveVersion word := by
  have field : Historical.SourceVersionField (word.raw : Int) := sourceField word
  cases flag : word.overwintered <;>
    simp [SourceEffective, Historical.SourceEffectiveVersion, field, effectiveVersion, flag, eq_comm]

/-- The executable reader exposes the existing source-field interpretation. -/
theorem read_sourceField (cursor : Fields.Cursor) (word : Word) (next : Fields.Cursor)
    (_decoded : read cursor = .ok (word, next)) :
    Historical.SourceVersionField (Int.ofNat word.raw) := sourceField word

/-- The executable reader exposes the existing effective-layout relation without
normalizing the retained raw source field. -/
theorem read_sourceEffective (cursor : Fields.Cursor) (word : Word) (next : Fields.Cursor)
    (_decoded : read cursor = .ok (word, next)) :
    Historical.SourceEffectiveVersion (Int.ofNat word.raw) word.overwintered
      (effectiveVersion word) :=
  (sourceEffective_iff word (effectiveVersion word)).mpr rfl

/-- The V1 selector tests the exact original word, rather than an alias or an
interpreted effective layout. -/
theorem selectsV1_iff_original (word : Word) :
    selectsV1 word = true ↔ word.original = UInt32.ofNat 1 := by
  simp [selectsV1]


/-- The raw/flag view selects V1 precisely for the unflagged raw value one. -/
theorem selectsV1_iff_raw_unflagged (word : Word) :
    selectsV1 word = true ↔ word.raw = 1 ∧ word.overwintered = false := by
  constructor
  · intro selected
    have original : word.original = UInt32.ofNat 1 :=
      (selectsV1_iff_original word).mp selected
    constructor
    · unfold Word.raw
      rw [original]
      decide
    · unfold Word.overwintered
      rw [original]
      decide
  · rintro ⟨raw, unflagged⟩
    apply (selectsV1_iff_original word).mpr
    apply UInt32.toNat.inj
    change word.original.toNat = 1
    simpa [raw, unflagged] using original_eq_raw_add_flag word
/-- V1Dispatch selects V1 exactly when its exact original-word predicate holds. -/
theorem dispatchV1_v1_iff (word : Word) :
    dispatchV1 word = .v1 word ↔ selectsV1 word = true := by
  unfold dispatchV1
  split <;> simp_all

/-- Unsupported dispatch retains the parsed word and is disjoint from structural
field failures returned by `read`. -/
theorem dispatchV1_unsupported_iff (word : Word) :
    dispatchV1 word = .unsupported word ↔ selectsV1 word = false := by
  unfold dispatchV1
  split <;> simp_all

/-- Exact V1 dispatch is equivalent to the exact four-byte word `1`. -/
theorem dispatchV1_v1_iff_original (word : Word) :
    dispatchV1 word = .v1 word ↔ word.original = UInt32.ofNat 1 := by
  rw [dispatchV1_v1_iff, selectsV1_iff_original]

end Zcash.Transaction.VersionWord
