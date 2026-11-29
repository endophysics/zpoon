import Init.Data.ByteArray.Lemmas
import Lean.Elab.Tactic.Omega
import Zcash.Encoding.Fields.Exec
import Zcash.Accounting.ArithmeticProofs

namespace Zcash.Encoding.Fields

open Zcash.Accounting

private theorem exceptMapOk {α β : Type} (f : α → β) (value : α) :
    f <$> (Except.ok value : Except DecodeError α) = Except.ok (f value) := rfl

private theorem exceptMapError {α β : Type} (f : α → β) (error : DecodeError) :
    f <$> (Except.error error : Except DecodeError α) = (Except.error error : Except DecodeError β) := rfl

private theorem exceptBindOk {α β : Type} (value : α) (f : α → Except DecodeError β) :
    (Except.ok value >>= f) = f value := rfl

private theorem exceptBindError {α β : Type} (error : DecodeError) (f : α → Except DecodeError β) :
    ((Except.error error : Except DecodeError α) >>= f) = Except.error error := rfl

private theorem exceptPure {α : Type} (value : α) :
    (pure value : Except DecodeError α) = Except.ok value := rfl

private theorem exceptThrow {α : Type} (error : DecodeError) :
    (throw error : Except DecodeError α) = Except.error error := rfl

attribute [local simp] exceptMapOk exceptMapError exceptBindOk exceptBindError exceptPure exceptThrow

/-- Advancing by zero does not change a cursor view. -/
theorem Cursor.advance_zero (cursor : Cursor) : cursor.advance 0 = cursor := by
  cases cursor
  simp [Cursor.advance]

/-- Consecutive advances combine their widths. -/
theorem Cursor.advance_add (cursor : Cursor) (first second : Nat) :
    (cursor.advance first).advance second = cursor.advance (first + second) := by
  cases cursor
  simp [Cursor.advance, Nat.add_assoc]

/-- A valid cursor can consume zero bytes. -/
theorem Cursor.Consumes.refl {cursor : Cursor} (valid : cursor.Valid) :
    cursor.Consumes cursor 0 := by
  refine ⟨valid, cursor.advance_zero, valid.1⟩

/-- Consecutive exact cursor transitions compose. -/
theorem Cursor.Consumes.trans {cursor middle next : Cursor} {first second : Nat}
    (before : cursor.Consumes middle first) (after : middle.Consumes next second) :
    cursor.Consumes next (first + second) := by
  rcases before with ⟨cursorValid, middleEq, _⟩
  subst middle
  rcases after with ⟨_, nextEq, nextWithin⟩
  refine ⟨cursorValid, ?_, ?_⟩
  · calc
      next = (cursor.advance first).advance second := nextEq
      _ = cursor.advance (first + second) := cursor.advance_add first second
  · simpa [Cursor.advance] using nextWithin

/-- An exact cursor transition uniquely fixes its endpoint. -/
theorem Cursor.Consumes.unique {cursor first second : Cursor} {width : Nat}
    (left : cursor.Consumes first width) (right : cursor.Consumes second width) :
    first = second := by
  rw [left.2.1, right.2.1]

/-- Exact transitions retain the same backing bytes. -/
theorem Cursor.Consumes.bytes_eq {cursor next : Cursor} {width : Nat}
    (consumes : cursor.Consumes next width) : next.bytes = cursor.bytes := by
  rw [consumes.2.1]
  rfl
/-- Exact transitions retain the same bounded-view limit. -/
theorem Cursor.Consumes.limit_eq {cursor next : Cursor} {width : Nat}
    (consumes : cursor.Consumes next width) : next.limit = cursor.limit := by
  rw [consumes.2.1]
  rfl

/-- Exact transitions advance the position by precisely their stated width. -/
theorem Cursor.Consumes.position_eq {cursor next : Cursor} {width : Nat}
    (consumes : cursor.Consumes next width) : next.position = cursor.position + width := by
  rw [consumes.2.1]
  rfl

/-- An exact transition fits entirely in the bounded input view. -/
theorem Cursor.Consumes.fits {cursor next : Cursor} {width : Nat}
    (consumes : cursor.Consumes next width) : cursor.position + width ≤ cursor.limit := by
  simpa [Cursor.Consumes.position_eq consumes] using consumes.2.2

/-- Every exact transition produces another valid cursor view. -/
theorem Cursor.Consumes.valid {cursor next : Cursor} {width : Nat}
    (consumes : cursor.Consumes next width) : next.Valid := by
  constructor
  · calc
      next.position = cursor.position + width := consumes.position_eq
      _ ≤ cursor.limit := consumes.fits
      _ = next.limit := consumes.limit_eq.symm
  · calc
      next.limit = cursor.limit := consumes.limit_eq
      _ ≤ cursor.bytes.size := consumes.1.2
      _ = next.bytes.size := congrArg ByteArray.size consumes.bytes_eq.symm

private theorem readLEUnchecked_exact (width : Nat) (cursor : Cursor) (value : Nat) (next : Cursor)
    (decoded : readLEUnchecked width cursor = .ok (value, next)) :
    value = littleEndianValue cursor.bytes cursor.position width ∧
    next.bytes = cursor.bytes ∧
    next.limit = cursor.limit ∧
    next.position = cursor.position + width := by
  induction width generalizing cursor value next with
  | zero =>
      have result : (0, cursor) = (value, next) := by
        simpa [readLEUnchecked] using decoded
      cases result
      exact ⟨rfl, rfl, rfl, rfl⟩
  | succ width induction =>
      cases byte : byteAt cursor.bytes cursor.position with
      | none =>
          simp [readLEUnchecked, byte] at decoded
      | some first =>
          cases recursive : readLEUnchecked width { cursor with position := cursor.position + 1 } with
          | error error =>
              simp [readLEUnchecked, byte, recursive] at decoded
          | ok result =>
              rcases result with ⟨tail, last⟩
              have recursiveExact := induction _ _ _ recursive
              rcases recursiveExact with ⟨tailExact, bytesExact, limitExact, positionExact⟩
              have output : (first.toNat + 256 * tail, last) = (value, next) := by
                simpa [readLEUnchecked, byte, recursive] using decoded
              obtain ⟨sameValue, sameNext⟩ := Prod.mk.inj output
              subst value
              subst next
              refine ⟨?_, bytesExact, limitExact, ?_⟩
              · simp [littleEndianValue, byteValue, byte, tailExact]
              · dsimp only at positionExact
                omega

private theorem byteAt_eq_some_of_lt (bytes : ByteArray) (offset : Nat)
    (within : offset < bytes.size) :
    byteAt bytes offset = some bytes[offset] := by
  cases bytes with
  | mk data =>
      simp [byteAt]

private theorem readLEUnchecked_complete (width : Nat) (cursor : Cursor)
    (within : cursor.position + width ≤ cursor.bytes.size) :
    readLEUnchecked width cursor =
      .ok (littleEndianValue cursor.bytes cursor.position width, cursor.advance width) := by
  induction width generalizing cursor with
  | zero =>
      simp [readLEUnchecked, littleEndianValue, Cursor.advance]
  | succ width induction =>
      have firstWithin : cursor.position < cursor.bytes.size := by
        omega
      have first :
          byteAt cursor.bytes cursor.position = some cursor.bytes[cursor.position] :=
        byteAt_eq_some_of_lt cursor.bytes cursor.position firstWithin
      have restWithin :
          (cursor.position + 1) + width ≤ cursor.bytes.size := by
        omega
      have rest := induction { cursor with position := cursor.position + 1 } restWithin
      simp [readLEUnchecked, first, rest, littleEndianValue, byteValue,
        Cursor.advance, Nat.add_comm] <;> omega

/-- Successful fixed-width reads preserve the source view and consume exactly their width. -/
theorem readLE_consumes (width : Nat) (cursor : Cursor) (value : Nat) (next : Cursor)
    (decoded : readLE width cursor = .ok (value, next)) :
    cursor.Valid ∧
    cursor.position + width ≤ cursor.limit ∧
    next.bytes = cursor.bytes ∧
    next.limit = cursor.limit ∧
    next.position = cursor.position + width := by
  by_cases valid : cursor.Valid
  · by_cases available : width ≤ cursor.remaining
    · have unchecked : readLEUnchecked width cursor = .ok (value, next) := by
        simpa [readLE, valid, available] using decoded
      have exact := readLEUnchecked_exact width cursor value next unchecked
      rcases exact with ⟨_, bytesExact, limitExact, positionExact⟩
      refine ⟨valid, ?_, bytesExact, limitExact, positionExact⟩
      dsimp [Cursor.remaining] at available
      have cursorWithin := valid.1
      omega
    · simp [readLE, valid, available] at decoded
  · simp [readLE, valid] at decoded

/-- Successful fixed-width reads return precisely the independently specified little-endian value. -/
theorem readLE_exact (width : Nat) (cursor : Cursor) (value : Nat) (next : Cursor)
    (decoded : readLE width cursor = .ok (value, next)) :
    value = littleEndianValue cursor.bytes cursor.position width := by
  by_cases valid : cursor.Valid
  · by_cases available : width ≤ cursor.remaining
    · have unchecked : readLEUnchecked width cursor = .ok (value, next) := by
        simpa [readLE, valid, available] using decoded
      exact (readLEUnchecked_exact width cursor value next unchecked).1
    · simp [readLE, valid, available] at decoded
  · simp [readLE, valid] at decoded

private theorem byteValue_lt_256 (bytes : ByteArray) (offset : Nat) :
    byteValue bytes offset < 256 := by
  cases found : byteAt bytes offset with
  | none =>
      simp [byteValue, found]
  | some byte =>
      simpa [byteValue, found] using UInt8.toNat_lt byte

/-- Every mathematical little-endian value fits the requested unsigned width. -/
theorem littleEndianValue_in_range (bytes : ByteArray) (offset width : Nat) :
    LEValueInRange width (littleEndianValue bytes offset width) := by
  unfold LEValueInRange
  induction width generalizing offset with
  | zero =>
      simp [littleEndianValue]
  | succ width induction =>
      rw [littleEndianValue_succ, Nat.pow_succ]
      have first := byteValue_lt_256 bytes offset
      have rest := induction (offset + 1)
      omega

/-- The independent little-endian relation carries an explicit unsigned-width bound. -/
theorem LESpec_value_range {width : Nat} {cursor next : Cursor} {value : Nat}
    (specified : LESpec width cursor value next) : LEValueInRange width value := by
  rw [specified.2]
  exact littleEndianValue_in_range cursor.bytes cursor.position width

/-- Successful fixed-width reads preserve their numerical width bound. -/
theorem readLE_value_range (width : Nat) (cursor : Cursor) (value : Nat) (next : Cursor)
    (decoded : readLE width cursor = .ok (value, next)) : LEValueInRange width value := by
  rw [readLE_exact width cursor value next decoded]
  exact littleEndianValue_in_range cursor.bytes cursor.position width

/-- Every bounded cursor-local little-endian relation is executable. -/
theorem readLE_complete (width : Nat) (cursor : Cursor) (value : Nat) (next : Cursor)
    (specified : LESpec width cursor value next) :
    readLE width cursor = .ok (value, next) := by
  rcases specified with ⟨consumes, valueExact⟩
  rcases consumes with ⟨valid, nextExact, nextWithin⟩
  have fits : cursor.position + width ≤ cursor.limit := by
    rw [nextExact] at nextWithin
    simpa [Cursor.advance] using nextWithin
  have available : width ≤ cursor.remaining := by
    unfold Cursor.remaining
    omega
  have sourceWithin : cursor.position + width ≤ cursor.bytes.size :=
    Nat.le_trans fits valid.2
  have completed := readLEUnchecked_complete width cursor sourceWithin
  simpa [readLE, valid, available, valueExact, nextExact] using completed

/-- Fixed-width execution is equivalent to the independent bounded-view relation. -/
theorem readLE_iff (width : Nat) (cursor : Cursor) (value : Nat) (next : Cursor) :
    readLE width cursor = .ok (value, next) ↔ LESpec width cursor value next := by
  constructor
  · intro decoded
    rcases readLE_consumes width cursor value next decoded with
      ⟨valid, fits, bytesExact, limitExact, positionExact⟩
    refine ⟨⟨valid, ?_, ?_⟩, readLE_exact width cursor value next decoded⟩
    · cases cursor
      cases next
      simp_all [Cursor.advance]
    · rw [positionExact]
      exact fits
  · exact readLE_complete width cursor value next

/-- Opaque-byte consumption is equivalent to the shared exact cursor-transition law. -/
theorem consume_iff (count : Nat) (cursor next : Cursor) :
    consume count cursor = .ok next ↔ cursor.Consumes next count := by
  constructor
  · intro decoded
    by_cases valid : cursor.Valid
    · by_cases available : count ≤ cursor.remaining
      · have result : cursor.advance count = next := by
          simpa [consume, valid, available] using decoded
        subst next
        refine ⟨valid, rfl, ?_⟩
        have cursorWithin := valid.1
        dsimp [Cursor.advance, Cursor.remaining] at available ⊢
        omega
      · simp [consume, valid, available] at decoded
    · simp [consume, valid] at decoded
  · intro consumes
    rcases consumes with ⟨valid, nextExact, nextWithin⟩
    have available : count ≤ cursor.remaining := by
      have within : cursor.position + count ≤ cursor.limit := by
        rw [nextExact] at nextWithin
        change cursor.position + count ≤ cursor.limit at nextWithin
        exact nextWithin
      unfold Cursor.remaining
      omega
    simp [consume, valid, available, nextExact]

private theorem valid_after_readLE (width : Nat) (cursor : Cursor) (value : Nat) (next : Cursor)
    (decoded : readLE width cursor = .ok (value, next)) : next.Valid := by
  rcases readLE_consumes width cursor value next decoded with
    ⟨valid, within, bytesExact, limitExact, positionExact⟩
  constructor
  · rw [positionExact, limitExact]
    exact within
  · rw [bytesExact, limitExact]
    exact valid.2

private theorem readI64_sound (cursor : Cursor) (value : Int) (next : Cursor)
    (decoded : readI64 cursor = .ok (value, next)) :
    value = signedI64Value cursor.bytes cursor.position ∧
    next.bytes = cursor.bytes ∧
    next.limit = cursor.limit ∧
    next.position = cursor.position + 8 := by
  cases wordDecoded : readLE 8 cursor with
  | error error =>
      simp [readI64, wordDecoded] at decoded
  | ok result =>
      rcases result with ⟨word, wordNext⟩
      have output : (signedI64FromWord word, wordNext) = (value, next) := by
        simpa [readI64, wordDecoded] using decoded
      obtain ⟨sameValue, sameNext⟩ := Prod.mk.inj output
      subst value
      subst next
      have wordExact := readLE_exact 8 cursor word wordNext wordDecoded
      have wordConsumes := readLE_consumes 8 cursor word wordNext wordDecoded
      rcases wordConsumes with ⟨_, _, bytesExact, limitExact, positionExact⟩
      refine ⟨?_, bytesExact, limitExact, positionExact⟩
      simp only [signedI64FromWord, signedI64Value, wordExact]

private theorem valid_of_readI64 (cursor : Cursor) (value : Int) (next : Cursor)
    (decoded : readI64 cursor = .ok (value, next)) : cursor.Valid := by
  cases wordDecoded : readLE 8 cursor with
  | error error =>
      simp [readI64, wordDecoded] at decoded
  | ok result =>
      rcases result with ⟨word, wordNext⟩
      exact (readLE_consumes 8 cursor word wordNext wordDecoded).1


/-- Every signed interpretation of an eight-byte word lies in the i64 domain. -/
theorem signedI64Value_in_range (bytes : ByteArray) (offset : Nat) :
    I64InRange (signedI64Value bytes offset) := by
  let word := littleEndianValue bytes offset 8
  have wordRange : LEValueInRange 8 word := by
    change LEValueInRange 8 (littleEndianValue bytes offset 8)
    exact littleEndianValue_in_range bytes offset 8
  unfold LEValueInRange at wordRange
  change word < 18_446_744_073_709_551_616 at wordRange
  have intRange : Int.ofNat word < 18_446_744_073_709_551_616 :=
    Int.ofNat_lt.mpr wordRange
  change I64InRange
    (if word < 9_223_372_036_854_775_808 then
      Int.ofNat word
    else
      Int.ofNat word - 18_446_744_073_709_551_616)
  unfold I64InRange minI64 maxI64
  simp only [Int.ofNat_eq_natCast] at intRange ⊢
  split <;> omega

/-- The independent i64 relation carries the representable signed range. -/
theorem I64Spec_value_range {cursor next : Cursor} {value : Int}
    (specified : I64Spec cursor value next) : I64InRange value := by
  rw [specified.2]
  exact signedI64Value_in_range cursor.bytes cursor.position

/-- Every bounded cursor-local i64 relation is executable. -/
theorem readI64_complete (cursor : Cursor) (value : Int) (next : Cursor)
    (specified : I64Spec cursor value next) :
    readI64 cursor = .ok (value, next) := by
  rcases specified with ⟨consumes, valueExact⟩
  let word := littleEndianValue cursor.bytes cursor.position 8
  have wordSpecified : LESpec 8 cursor word next := ⟨consumes, rfl⟩
  have wordDecoded := readLE_complete 8 cursor word next wordSpecified
  have signedExact : signedI64FromWord word = value := by
    rw [valueExact]
    simp [word, signedI64FromWord, signedI64Value]
  simp [readI64, wordDecoded, signedExact]

/-- Successful signed i64 reads consume exactly eight bytes in the same view. -/
theorem readI64_consumes (cursor : Cursor) (value : Int) (next : Cursor)
    (decoded : readI64 cursor = .ok (value, next)) : cursor.Consumes next 8 := by
  cases wordDecoded : readLE 8 cursor with
  | error error =>
      simp [readI64, wordDecoded] at decoded
  | ok result =>
      rcases result with ⟨word, wordNext⟩
      have output : (signedI64FromWord word, wordNext) = (value, next) := by
        simpa [readI64, wordDecoded] using decoded
      obtain ⟨_, sameNext⟩ := Prod.mk.inj output
      subst next
      exact (readLE_iff 8 cursor word wordNext).mp wordDecoded |>.1

/-- Signed i64 execution is equivalent to its independent bounded-view relation. -/
theorem readI64_iff (cursor : Cursor) (value : Int) (next : Cursor) :
    readI64 cursor = .ok (value, next) ↔ I64Spec cursor value next := by
  constructor
  · intro decoded
    exact ⟨readI64_consumes cursor value next decoded,
      (readI64_sound cursor value next decoded).1⟩
  · exact readI64_complete cursor value next

/-- Successful signed i64 reads preserve their representable signed range. -/
theorem readI64_value_range (cursor : Cursor) (value : Int) (next : Cursor)
    (decoded : readI64 cursor = .ok (value, next)) : I64InRange value :=
  I64Spec_value_range (readI64_iff cursor value next |>.mp decoded)

/-- A successful amount decode has the signedness-dependent Zcash range and exact i64 source value. -/
theorem readAmount_sound (signed : Bool) (cursor : Cursor) (value : Int) (next : Cursor)
    (decoded : readAmount signed cursor = .ok (value, next)) :
    cursor.Valid ∧
    ValidAmount signed value ∧
    value = signedI64Value cursor.bytes cursor.position ∧
    next.bytes = cursor.bytes ∧
    next.limit = cursor.limit ∧
    next.position = cursor.position + 8 := by
  cases i64Decoded : readI64 cursor with
  | error error =>
      simp [readAmount, i64Decoded] at decoded
  | ok result =>
      rcases result with ⟨rawValue, rawNext⟩
      cases amountChecked : checkedAmount signed rawValue with
      | none =>
          simp [readAmount, i64Decoded, amountChecked] at decoded
      | some checkedValue =>
          have output : (checkedValue, rawNext) = (value, next) := by
            simpa [readAmount, i64Decoded, amountChecked] using decoded
          obtain ⟨sameValue, sameNext⟩ := Prod.mk.inj output
          subst value
          subst next
          have amountExact := (checkedAmount_iff signed rawValue checkedValue).mp amountChecked
          have i64Exact := readI64_sound cursor rawValue rawNext i64Decoded
          rcases i64Exact with ⟨rawExact, bytesExact, limitExact, positionExact⟩
          rcases amountExact with ⟨rawValid, checkedEqualsRaw⟩
          have cursorValid := valid_of_readI64 cursor rawValue rawNext i64Decoded
          refine ⟨cursorValid, ?_, ?_, bytesExact, limitExact, positionExact⟩
          · simpa [checkedEqualsRaw] using rawValid
          · simpa [checkedEqualsRaw] using rawExact

private theorem compact64_first_fields (cursor : Cursor) (tag : Nat) (afterTag : Cursor)
    (decoded : readLE 1 cursor = .ok (tag, afterTag)) :
    cursor.Valid ∧
    cursor.position + 1 ≤ cursor.limit ∧
    tag = littleEndianValue cursor.bytes cursor.position 1 ∧
    afterTag.bytes = cursor.bytes ∧
    afterTag.limit = cursor.limit ∧
    afterTag.position = cursor.position + 1 := by
  rcases readLE_consumes 1 cursor tag afterTag decoded with
    ⟨valid, within, bytesExact, limitExact, positionExact⟩
  exact ⟨valid, within, readLE_exact 1 cursor tag afterTag decoded,
    bytesExact, limitExact, positionExact⟩

private theorem compact64_payload_fields (width : Nat) (cursor : Cursor) (value : Nat) (next : Cursor)
    (decoded : readLE width cursor = .ok (value, next)) :
    cursor.Valid ∧
    cursor.position + width ≤ cursor.limit ∧
    value = littleEndianValue cursor.bytes cursor.position width ∧
    next.bytes = cursor.bytes ∧
    next.limit = cursor.limit ∧
    next.position = cursor.position + width := by
  rcases readLE_consumes width cursor value next decoded with
    ⟨valid, within, bytesExact, limitExact, positionExact⟩
  exact ⟨valid, within, readLE_exact width cursor value next decoded,
    bytesExact, limitExact, positionExact⟩

/-- Successful full-u64 CompactSize decoding implies its exact minimal canonical representation. -/
theorem readCompactSize64_sound (cursor : Cursor) (value : Nat) (next : Cursor)
    (decoded : readCompactSize64 cursor = .ok (value, next)) :
    ∃ width, CanonicalCompactSize64 cursor.bytes cursor.position value width ∧
      next.bytes = cursor.bytes ∧
      next.limit = cursor.limit ∧
      next.position = cursor.position + width ∧
      cursor.Valid ∧ next.position ≤ cursor.limit := by
  cases tagDecoded : readLE 1 cursor with
  | error error =>
      simp [readCompactSize64, tagDecoded] at decoded
  | ok tagResult =>
      rcases tagResult with ⟨tag, afterTag⟩
      have tagFields := compact64_first_fields cursor tag afterTag tagDecoded
      rcases tagFields with
        ⟨cursorValid, tagWithin, tagExact, tagBytes, tagLimit, tagPosition⟩
      by_cases small : tag ≤ 252
      · have result : (tag, afterTag) = (value, next) := by
          simpa [readCompactSize64, tagDecoded, small] using decoded
        obtain ⟨sameValue, sameNext⟩ := Prod.mk.inj result
        subst value
        subst next
        refine ⟨1, ?_, tagBytes, tagLimit, tagPosition, cursorValid, ?_⟩
        simp only [CanonicalCompactSize64]
        have widthExact : 1 = compactSizeWidth tag := by
          simp [compactSizeWidth, small]
        exact ⟨widthExact, Nat.le_trans tagWithin cursorValid.2, small, tagExact.symm⟩
        rw [tagPosition]
        exact tagWithin
      · by_cases is253 : tag = 253
        · cases payloadDecoded : readLE 2 afterTag with
          | error error =>
              simp [readCompactSize64, tagDecoded, is253, payloadDecoded] at decoded
          | ok payloadResult =>
              rcases payloadResult with ⟨payload, payloadNext⟩
              have payloadFields := compact64_payload_fields 2 afterTag payload payloadNext payloadDecoded
              rcases payloadFields with
                ⟨_, payloadWithin, payloadExact, payloadBytes, payloadLimit, payloadPosition⟩
              by_cases minimum : 253 ≤ payload
              · by_cases maximum : payload ≤ 65_535
                · have result : (payload, payloadNext) = (value, next) := by
                    simpa [readCompactSize64, tagDecoded, small, is253, payloadDecoded,
                      minimum, maximum] using decoded
                  obtain ⟨sameValue, sameNext⟩ := Prod.mk.inj result
                  subst value
                  subst next
                  have sourceWithin : cursor.position + 3 ≤ cursor.limit := by
                    omega
                  have payloadSourceExact :
                      littleEndianValue cursor.bytes (cursor.position + 1) 2 = payload := by
                    simpa [tagBytes, tagPosition] using payloadExact.symm
                  refine ⟨3, ?_, ?_, ?_, ?_, cursorValid, ?_⟩
                  · simp only [CanonicalCompactSize64]
                    have notTiny : ¬ payload ≤ 252 := by omega
                    have widthExact : 3 = compactSizeWidth payload := by
                      simp [compactSizeWidth, notTiny, maximum]
                    exact ⟨widthExact, Nat.le_trans sourceWithin cursorValid.2, minimum, maximum,
                      tagExact.symm.trans is253, payloadSourceExact⟩
                  · exact payloadBytes.trans tagBytes
                  · exact payloadLimit.trans tagLimit
                  · omega
                  · omega
                · simp [readCompactSize64, tagDecoded, is253, payloadDecoded,
                    minimum, maximum] at decoded
              · simp [readCompactSize64, tagDecoded, is253, payloadDecoded,
                  minimum] at decoded
        · by_cases is254 : tag = 254
          · cases payloadDecoded : readLE 4 afterTag with
            | error error =>
                simp [readCompactSize64, tagDecoded, is254, payloadDecoded] at decoded
            | ok payloadResult =>
                rcases payloadResult with ⟨payload, payloadNext⟩
                have payloadFields := compact64_payload_fields 4 afterTag payload payloadNext payloadDecoded
                rcases payloadFields with
                  ⟨_, payloadWithin, payloadExact, payloadBytes, payloadLimit, payloadPosition⟩
                by_cases minimum : 65_536 ≤ payload
                · by_cases maximum : payload ≤ 4_294_967_295
                  · have result : (payload, payloadNext) = (value, next) := by
                      simpa [readCompactSize64, tagDecoded, small, is253, is254, payloadDecoded,
                        minimum, maximum] using decoded
                    obtain ⟨sameValue, sameNext⟩ := Prod.mk.inj result
                    subst value
                    subst next
                    have sourceWithin : cursor.position + 5 ≤ cursor.limit := by
                      omega
                    have payloadSourceExact :
                        littleEndianValue cursor.bytes (cursor.position + 1) 4 = payload := by
                      simpa [tagBytes, tagPosition] using payloadExact.symm
                    refine ⟨5, ?_, ?_, ?_, ?_, cursorValid, ?_⟩
                    · simp only [CanonicalCompactSize64]
                      have notTiny : ¬ payload ≤ 252 := by omega
                      have notShort : ¬ payload ≤ 65_535 := by omega
                      have widthExact : 5 = compactSizeWidth payload := by
                        simp [compactSizeWidth, notTiny, notShort, maximum]
                      exact ⟨widthExact, Nat.le_trans sourceWithin cursorValid.2, minimum, maximum,
                        tagExact.symm.trans is254, payloadSourceExact⟩
                    · exact payloadBytes.trans tagBytes
                    · exact payloadLimit.trans tagLimit
                    · omega
                    · omega
                  · simp [readCompactSize64, tagDecoded, is254, payloadDecoded,
                      minimum, maximum] at decoded
                · simp [readCompactSize64, tagDecoded, is254, payloadDecoded,
                    minimum] at decoded
          · by_cases is255 : tag = 255
            · cases payloadDecoded : readLE 8 afterTag with
              | error error =>
                  simp [readCompactSize64, tagDecoded, is255, payloadDecoded] at decoded
              | ok payloadResult =>
                  rcases payloadResult with ⟨payload, payloadNext⟩
                  have payloadFields := compact64_payload_fields 8 afterTag payload payloadNext payloadDecoded
                  rcases payloadFields with
                    ⟨_, payloadWithin, payloadExact, payloadBytes, payloadLimit, payloadPosition⟩
                  by_cases minimum : 4_294_967_296 ≤ payload
                  · by_cases maximum : payload ≤ maxCompactSize64
                    · have result : (payload, payloadNext) = (value, next) := by
                        simpa [readCompactSize64, tagDecoded, small, is253, is254, is255,
                          payloadDecoded, minimum, maximum] using decoded
                      obtain ⟨sameValue, sameNext⟩ := Prod.mk.inj result
                      subst value
                      subst next
                      have sourceWithin : cursor.position + 9 ≤ cursor.limit := by
                        omega
                      have payloadSourceExact :
                          littleEndianValue cursor.bytes (cursor.position + 1) 8 = payload := by
                        simpa [tagBytes, tagPosition] using payloadExact.symm
                      refine ⟨9, ?_, ?_, ?_, ?_, cursorValid, ?_⟩
                      · simp only [CanonicalCompactSize64]
                        have notTiny : ¬ payload ≤ 252 := by omega
                        have notShort : ¬ payload ≤ 65_535 := by omega
                        have notMedium : ¬ payload ≤ 4_294_967_295 := by omega
                        have widthExact : 9 = compactSizeWidth payload := by
                          simp [compactSizeWidth, notTiny, notShort, notMedium]
                        exact ⟨widthExact, Nat.le_trans sourceWithin cursorValid.2, minimum, maximum,
                          tagExact.symm.trans is255, payloadSourceExact⟩
                      · exact payloadBytes.trans tagBytes
                      · exact payloadLimit.trans tagLimit
                      · omega
                      · omega
                    · simp [readCompactSize64, tagDecoded, is255,
                        payloadDecoded, minimum, maximum] at decoded
                  · simp [readCompactSize64, tagDecoded, is255,
                      payloadDecoded, minimum] at decoded
            · simp [readCompactSize64, tagDecoded, small, is253, is254, is255] at decoded

private theorem compactSizeWidth_cases (value : Nat) :
    compactSizeWidth value = 1 ∨ compactSizeWidth value = 3 ∨
      compactSizeWidth value = 5 ∨ compactSizeWidth value = 9 := by
  by_cases tiny : value ≤ 252
  · simp [compactSizeWidth, tiny]
  by_cases short : value ≤ 65_535
  · simp [compactSizeWidth, tiny, short]
  by_cases medium : value ≤ 4_294_967_295
  · simp [compactSizeWidth, tiny, short, medium]
  · simp [compactSizeWidth, tiny, short, medium]

/-- Every bounded cursor-local canonical full-u64 CompactSize relation is executable. -/
theorem readCompactSize64_complete (cursor : Cursor) (value : Nat) (next : Cursor)
    (specified : CompactSize64Spec cursor value next) :
    readCompactSize64 cursor = .ok (value, next) := by
  rcases specified with ⟨width, canonical, consumes⟩
  rcases compactSizeWidth_cases value with widthOne | widthThree | widthFive | widthNine
  · have widthExact : width = 1 := canonical.1.trans widthOne
    subst width
    simp only [CanonicalCompactSize64] at canonical
    rcases canonical with ⟨_, _, small, valueExact⟩
    have decoded := readLE_complete 1 cursor value next ⟨consumes, valueExact.symm⟩
    simp [readCompactSize64, decoded, small]
  · have widthExact : width = 3 := canonical.1.trans widthThree
    subst width
    simp only [CanonicalCompactSize64] at canonical
    rcases canonical with ⟨_, _, minimum, maximum, tagExact, valueExact⟩
    let afterTag := cursor.advance 1
    have tagConsumes : cursor.Consumes afterTag 1 := by
      refine ⟨consumes.1, rfl, ?_⟩
      have allFits := Cursor.Consumes.fits consumes
      dsimp [afterTag, Cursor.advance]
      omega
    have tagDecoded := readLE_complete 1 cursor 253 afterTag
      ⟨tagConsumes, by simpa [afterTag, Cursor.advance] using tagExact.symm⟩
    have payloadConsumes : afterTag.Consumes next 2 := by
      refine ⟨tagConsumes.valid, ?_, ?_⟩
      · calc
          next = cursor.advance 3 := consumes.2.1
          _ = (cursor.advance 1).advance 2 := (cursor.advance_add 1 2).symm
          _ = afterTag.advance 2 := by rfl
      · simpa [afterTag, Cursor.advance] using consumes.2.2
    have payloadDecoded := readLE_complete 2 afterTag value next
      ⟨payloadConsumes, by simpa [afterTag, Cursor.advance] using valueExact.symm⟩
    simp [readCompactSize64, tagDecoded, payloadDecoded, minimum, maximum]
  · have widthExact : width = 5 := canonical.1.trans widthFive
    subst width
    simp only [CanonicalCompactSize64] at canonical
    rcases canonical with ⟨_, _, minimum, maximum, tagExact, valueExact⟩
    let afterTag := cursor.advance 1
    have tagConsumes : cursor.Consumes afterTag 1 := by
      refine ⟨consumes.1, rfl, ?_⟩
      have allFits := Cursor.Consumes.fits consumes
      dsimp [afterTag, Cursor.advance]
      omega
    have tagDecoded := readLE_complete 1 cursor 254 afterTag
      ⟨tagConsumes, by simpa [afterTag, Cursor.advance] using tagExact.symm⟩
    have payloadConsumes : afterTag.Consumes next 4 := by
      refine ⟨tagConsumes.valid, ?_, ?_⟩
      · calc
          next = cursor.advance 5 := consumes.2.1
          _ = (cursor.advance 1).advance 4 := (cursor.advance_add 1 4).symm
          _ = afterTag.advance 4 := by rfl
      · simpa [afterTag, Cursor.advance] using consumes.2.2
    have payloadDecoded := readLE_complete 4 afterTag value next
      ⟨payloadConsumes, by simpa [afterTag, Cursor.advance] using valueExact.symm⟩
    simp [readCompactSize64, tagDecoded, payloadDecoded, minimum, maximum]
  · have widthExact : width = 9 := canonical.1.trans widthNine
    subst width
    simp only [CanonicalCompactSize64] at canonical
    rcases canonical with ⟨_, _, minimum, maximum, tagExact, valueExact⟩
    let afterTag := cursor.advance 1
    have tagConsumes : cursor.Consumes afterTag 1 := by
      refine ⟨consumes.1, rfl, ?_⟩
      have allFits := Cursor.Consumes.fits consumes
      dsimp [afterTag, Cursor.advance]
      omega
    have tagDecoded := readLE_complete 1 cursor 255 afterTag
      ⟨tagConsumes, by simpa [afterTag, Cursor.advance] using tagExact.symm⟩
    have payloadConsumes : afterTag.Consumes next 8 := by
      refine ⟨tagConsumes.valid, ?_, ?_⟩
      · calc
          next = cursor.advance 9 := consumes.2.1
          _ = (cursor.advance 1).advance 8 := (cursor.advance_add 1 8).symm
          _ = afterTag.advance 8 := by rfl
      · simpa [afterTag, Cursor.advance] using consumes.2.2
    have payloadDecoded := readLE_complete 8 afterTag value next
      ⟨payloadConsumes, by simpa [afterTag, Cursor.advance] using valueExact.symm⟩
    simp [readCompactSize64, tagDecoded, payloadDecoded, minimum, maximum]

/-- Full-u64 CompactSize execution is equivalent to its independent bounded-view relation. -/
theorem readCompactSize64_iff (cursor : Cursor) (value : Nat) (next : Cursor) :
    readCompactSize64 cursor = .ok (value, next) ↔ CompactSize64Spec cursor value next := by
  constructor
  · intro decoded
    rcases readCompactSize64_sound cursor value next decoded with
      ⟨width, canonical, bytesExact, limitExact, positionExact, valid, nextWithin⟩
    refine ⟨width, canonical, ⟨valid, ?_, nextWithin⟩⟩
    cases cursor
    cases next
    simp_all [Cursor.advance]
  · exact readCompactSize64_complete cursor value next

/-- Successful message CompactSize decoding is full-u64 canonical decoding plus Zebra's message bound. -/
theorem readCompactSize_sound (cursor : Cursor) (value : Nat) (next : Cursor)
    (decoded : readCompactSize cursor = .ok (value, next)) :
    ∃ width, CanonicalCompactSizeMessage cursor.bytes cursor.position value width := by
  cases fullDecoded : readCompactSize64 cursor with
  | error error =>
      simp [readCompactSize, fullDecoded] at decoded
  | ok fullResult =>
      rcases fullResult with ⟨fullValue, fullNext⟩
      by_cases bounded : fullValue ≤ maxCompactSizeMessage
      · have result : (fullValue, fullNext) = (value, next) := by
          simpa [readCompactSize, fullDecoded, bounded] using decoded
        obtain ⟨sameValue, sameNext⟩ := Prod.mk.inj result
        subst value
        subst next
        rcases readCompactSize64_sound cursor fullValue fullNext fullDecoded with
          ⟨width, canonical, _, _, _, _, _⟩
        exact ⟨width, canonical, bounded⟩
      · simp [readCompactSize, fullDecoded, bounded] at decoded

/-- Successful message CompactSize decoding advances the cursor by its exact canonical width. -/
theorem readCompactSize_consumes (cursor : Cursor) (value : Nat) (next : Cursor)
    (decoded : readCompactSize cursor = .ok (value, next)) :
    ∃ width, CanonicalCompactSizeMessage cursor.bytes cursor.position value width ∧
      next.bytes = cursor.bytes ∧ next.limit = cursor.limit ∧
      next.position = cursor.position + width := by
  cases fullDecoded : readCompactSize64 cursor with
  | error error =>
      simp [readCompactSize, fullDecoded] at decoded
  | ok fullResult =>
      rcases fullResult with ⟨fullValue, fullNext⟩
      by_cases bounded : fullValue ≤ maxCompactSizeMessage
      · have resultExact : (fullValue, fullNext) = (value, next) := by
          simpa [readCompactSize, fullDecoded, bounded] using decoded
        obtain ⟨sameValue, sameNext⟩ := Prod.mk.inj resultExact
        subst value
        subst next
        rcases readCompactSize64_sound cursor fullValue fullNext fullDecoded with
          ⟨width, canonical, bytesExact, limitExact, positionExact, _, _⟩
        exact ⟨width, ⟨canonical, bounded⟩, bytesExact, limitExact, positionExact⟩
      · simp [readCompactSize, fullDecoded, bounded] at decoded

/-- Successful transparent-output decoding preserves the opaque script source range and exact field cursor. -/
theorem readOutput_consumes (cursor : Cursor) (output : Output)
    (decoded : readOutput cursor = .ok output) : OutputWireSpec cursor output := by
  cases amountDecoded : readAmount false cursor with
  | error error =>
      simp [readOutput, amountDecoded] at decoded
  | ok amountResult =>
      rcases amountResult with ⟨amount, afterValue⟩
      cases lengthDecoded : readCompactSize afterValue with
      | error error =>
          simp [readOutput, amountDecoded, lengthDecoded] at decoded
      | ok lengthResult =>
          rcases lengthResult with ⟨scriptLength, afterLength⟩
          by_cases scriptBounded : scriptLength ≤ maxScriptLength
          · cases scriptDecoded : consume scriptLength afterLength with
            | error error =>
                simp [readOutput, amountDecoded, lengthDecoded, scriptBounded, scriptDecoded] at decoded
            | ok scriptNext =>
                have result :
                    { value := amount, scriptOffset := afterLength.position,
                      scriptLength := scriptLength, next := scriptNext } = output := by
                  simpa [readOutput, amountDecoded, lengthDecoded, scriptBounded, scriptDecoded]
                    using decoded
                subst output
                have amountSound := readAmount_sound false cursor amount afterValue amountDecoded
                rcases amountSound with
                  ⟨cursorValid, amountValid, amountExact, valueBytes, valueLimit, valuePosition⟩
                rcases readCompactSize_consumes afterValue scriptLength afterLength lengthDecoded with
                  ⟨lengthWidth, lengthCanonical, lengthBytes, lengthLimit, lengthPosition⟩
                have outputCanonical :
                    CanonicalCompactSizeMessage cursor.bytes (cursor.position + 8)
                      scriptLength lengthWidth := by
                  simpa [valueBytes, valuePosition] using lengthCanonical
                by_cases lengthCursorValid : afterLength.Valid
                · by_cases scriptAvailable : scriptLength ≤ afterLength.remaining
                  · have advanced : afterLength.advance scriptLength = scriptNext := by
                      simpa [consume, lengthCursorValid, scriptAvailable] using scriptDecoded
                    have consumed :
                        { afterLength with position := afterLength.position + scriptLength } = scriptNext := by
                      simpa [Cursor.advance] using advanced
                    have nextBytes : scriptNext.bytes = cursor.bytes := by
                      rw [← consumed, lengthBytes, valueBytes]
                    have nextLimit : scriptNext.limit = cursor.limit := by
                      rw [← consumed, lengthLimit, valueLimit]
                    have nextPosition :
                        scriptNext.position = afterLength.position + scriptLength := by
                      rw [← consumed]
                    have nextWithin : scriptNext.position ≤ cursor.limit := by
                      dsimp [Cursor.remaining] at scriptAvailable
                      have lengthWithin := lengthCursorValid.1
                      have scriptWithinAfter :
                          afterLength.position + scriptLength ≤ afterLength.limit := by
                        omega
                      calc
                        scriptNext.position = afterLength.position + scriptLength := nextPosition
                        _ ≤ afterLength.limit := scriptWithinAfter
                        _ = afterValue.limit := lengthLimit
                        _ = cursor.limit := valueLimit
                    refine ⟨cursorValid, nextBytes, nextLimit, nextWithin, amountValid,
                      amountExact, scriptBounded, ?_⟩
                    refine ⟨lengthWidth, outputCanonical, ?_, ?_⟩
                    · simpa only [valuePosition] using lengthPosition
                    · exact nextPosition
                  · simp [consume, lengthCursorValid, scriptAvailable] at scriptDecoded
                · simp [consume, lengthCursorValid] at scriptDecoded
          · simp [readOutput, amountDecoded, lengthDecoded, scriptBounded] at decoded


/-- Appending a little-endian field changes only the suffix after its supplied prefix. -/
theorem appendLE_prefix (out : ByteArray) (width value : Nat) :
    appendLE out width value = out ++ appendLE ByteArray.empty width value := by
  induction width generalizing out value with
  | zero =>
      simp [appendLE]
  | succ width induction =>
      simp only [appendLE]
      rw [induction (out.push _) _, induction (ByteArray.empty.push _) _]
      rw [← ByteArray.append_toByteArray_singleton,
        ← ByteArray.append_toByteArray_singleton]
      simp only [ByteArray.append_assoc, ByteArray.empty_append]

/-- Appending a little-endian field increases the destination length by its width. -/
theorem appendLE_size (out : ByteArray) (width value : Nat) :
    (appendLE out width value).size = out.size + width := by
  induction width generalizing out value with
  | zero =>
      simp [appendLE]
  | succ width induction =>
      simp only [appendLE]
      rw [induction (out.push _) _]
      simp [Nat.add_assoc] <;> omega

private theorem appendLE_getElem_prefix (out : ByteArray) (width value index : Nat)
    (within : index < out.size) :
    (appendLE out width value)[index]! = out[index]! := by
  induction width generalizing out value with
  | zero =>
      simp [appendLE]
  | succ width induction =>
      simp only [appendLE]
      calc
        (appendLE (out.push (UInt8.ofNat (value % 256))) width (value / 256))[index]! =
            (out.push (UInt8.ofNat (value % 256)))[index]! :=
          induction (out.push _) _ (by
            simp only [ByteArray.size_push]
            omega)
        _ = out[index]! :=
          ByteArray.getElem!_push_lt out (UInt8.ofNat (value % 256)) index within

/-- Appending a field preserves every byte of the supplied prefix. -/
private theorem byteAt_appendLE_prefix (out : ByteArray) (width value index : Nat)
    (within : index < out.size) :
    byteAt (appendLE out width value) index = byteAt out index := by
  have appendedWithin : index < (appendLE out width value).size := by
    rw [appendLE_size]
    omega
  rw [byteAt_eq_some_of_lt _ _ appendedWithin, byteAt_eq_some_of_lt _ _ within]
  congr 1
  rw [← getElem!_pos _ index appendedWithin, ← getElem!_pos _ index within]
  exact appendLE_getElem_prefix out width value index within

/-- The value represented by appended little-endian bytes is the requested low-width residue. -/
theorem appendLE_value (out : ByteArray) (width value : Nat) :
    littleEndianValue (appendLE out width value) out.size width = value % 256 ^ width := by
  induction width generalizing out value with
  | zero =>
      simp [littleEndianValue, Nat.mod_one]
  | succ width induction =>
      simp only [appendLE]
      have firstWithin :
          out.size <
            (appendLE (out.push (UInt8.ofNat (value % 256))) width (value / 256)).size := by
        rw [appendLE_size]
        simp only [ByteArray.size_push]
        omega
      have firstGet :
          (appendLE (out.push (UInt8.ofNat (value % 256))) width (value / 256))[out.size] =
            UInt8.ofNat (value % 256) := by
        rw [← getElem!_pos _ out.size firstWithin]
        rw [appendLE_getElem_prefix (out.push _) width _ out.size (by
          simp only [ByteArray.size_push]
          omega)]
        exact ByteArray.getElem!_push_eq out (UInt8.ofNat (value % 256))
      have firstByte :
          byteAt (appendLE (out.push (UInt8.ofNat (value % 256))) width (value / 256))
            out.size = some (UInt8.ofNat (value % 256)) := by
        calc
          byteAt (appendLE (out.push (UInt8.ofNat (value % 256))) width (value / 256))
              out.size =
              some (appendLE (out.push (UInt8.ofNat (value % 256))) width
                (value / 256))[out.size] :=
            byteAt_eq_some_of_lt _ out.size firstWithin
          _ = some (UInt8.ofNat (value % 256)) := congrArg some firstGet
      have remainderWithin : value % 256 < UInt8.size := by
        simpa using Nat.mod_lt value (by omega : 0 < 256)
      have firstValue :
          byteValue (appendLE (out.push (UInt8.ofNat (value % 256))) width (value / 256))
            out.size = value % 256 := by
        simp [byteValue, firstByte]
      have tail := induction (out.push (UInt8.ofNat (value % 256))) (value / 256)
      have tailExact :
          littleEndianValue
              (appendLE (out.push (UInt8.ofNat (value % 256))) width (value / 256))
              (out.size + 1) width =
            (value / 256) % 256 ^ width := by
        simpa only [ByteArray.size_push] using tail
      rw [littleEndianValue_succ, firstValue, tailExact]
      symm
      simpa [Nat.pow_succ, Nat.mul_comm] using
        (Nat.mod_mul (a := 256) (b := 256 ^ width) (x := value))

/-- A width-bounded value appended after any prefix satisfies the little-endian relation. -/
theorem appendLE_spec (out : ByteArray) (width value : Nat)
    (bounded : value < 256 ^ width) :
    LESpec width
      { bytes := appendLE out width value
        position := out.size
        limit := (appendLE out width value).size }
      value
      { bytes := appendLE out width value
        position := out.size + width
        limit := (appendLE out width value).size } := by
  refine ⟨?_, ?_⟩
  · refine ⟨?_, rfl, ?_⟩
    · constructor
      · rw [appendLE_size]
        change out.size ≤ out.size + width
        omega
      · exact Nat.le_refl _
    · rw [appendLE_size]
      change out.size + width ≤ out.size + width
      exact Nat.le_refl _
  · rw [appendLE_value, Nat.mod_eq_of_lt bounded]

/-- Appending an i64 changes only the suffix after its supplied prefix. -/
theorem appendI64_prefix (out : ByteArray) (value : Int) :
    appendI64 out value = out ++ appendI64 ByteArray.empty value := by
  exact appendLE_prefix out 8 (i64Bits value)

private theorem appendLE_pair_prefix (out : ByteArray) (tagWidth tag payloadWidth value : Nat) :
    appendLE (appendLE out tagWidth tag) payloadWidth value =
      out ++ appendLE (appendLE ByteArray.empty tagWidth tag) payloadWidth value := by
  calc
    appendLE (appendLE out tagWidth tag) payloadWidth value =
        appendLE out tagWidth tag ++ appendLE ByteArray.empty payloadWidth value :=
      appendLE_prefix (appendLE out tagWidth tag) payloadWidth value
    _ = (out ++ appendLE ByteArray.empty tagWidth tag) ++
        appendLE ByteArray.empty payloadWidth value := by
      rw [appendLE_prefix]
    _ = out ++ (appendLE ByteArray.empty tagWidth tag ++
        appendLE ByteArray.empty payloadWidth value) := ByteArray.append_assoc
    _ = out ++ appendLE (appendLE ByteArray.empty tagWidth tag) payloadWidth value :=
      congrArg (fun bytes => out ++ bytes)
        (appendLE_prefix (appendLE ByteArray.empty tagWidth tag) payloadWidth value).symm

/-- Appending canonical CompactSize changes only the suffix after its supplied prefix. -/
theorem appendCompactSize64_prefix (out : ByteArray) (value : Nat) :
    appendCompactSize64 out value =
      out ++ appendCompactSize64 ByteArray.empty value := by
  unfold appendCompactSize64
  split
  · exact appendLE_prefix out 1 value
  · split
    · exact appendLE_pair_prefix out 1 253 2 value
    · split
      · exact appendLE_pair_prefix out 1 254 4 value
      · exact appendLE_pair_prefix out 1 255 8 value

/-- Canonical CompactSize appending advances the output by its exact minimal width. -/
theorem appendCompactSize64_size (out : ByteArray) (value : Nat) :
    (appendCompactSize64 out value).size = out.size + compactSizeWidth value := by
  unfold appendCompactSize64
  split
  · rw [appendLE_size]
    simp [compactSizeWidth, ‹value ≤ 252›]
  · split
    · rw [appendLE_size, appendLE_size]
      simp [compactSizeWidth, ‹¬ value ≤ 252›, ‹value ≤ 65_535›, Nat.add_assoc]
    · split
      · rw [appendLE_size, appendLE_size]
        simp [compactSizeWidth, ‹¬ value ≤ 252›, ‹¬ value ≤ 65_535›,
          ‹value ≤ 4_294_967_295›, Nat.add_assoc]
      · rw [appendLE_size, appendLE_size]
        simp [compactSizeWidth, ‹¬ value ≤ 252›, ‹¬ value ≤ 65_535›,
          ‹¬ value ≤ 4_294_967_295›, Nat.add_assoc]

/-- Reading an appended width-bounded field recovers its value and precise endpoint. -/
theorem readLE_appendLE (out : ByteArray) (width value : Nat)
    (bounded : value < 256 ^ width) :
    readLE width
      { bytes := appendLE out width value
        position := out.size
        limit := (appendLE out width value).size } =
      .ok (value,
        { bytes := appendLE out width value
          position := out.size + width
          limit := (appendLE out width value).size }) :=
  (readLE_iff width
    { bytes := appendLE out width value
      position := out.size
      limit := (appendLE out width value).size }
    value
    { bytes := appendLE out width value
      position := out.size + width
      limit := (appendLE out width value).size }).mpr
    (appendLE_spec out width value bounded)

/-- On fixed source ranges, little-endian meaning uniquely determines every consumed byte. -/
theorem LESpec_extract_unique (width : Nat) (left leftNext right rightNext : Cursor) (value : Nat)
    (leftSpecified : LESpec width left value leftNext)
    (rightSpecified : LESpec width right value rightNext) :
    left.bytes.extract left.position leftNext.position =
      right.bytes.extract right.position rightNext.position := by
  induction width generalizing left leftNext right rightNext value with
  | zero =>
      rcases leftSpecified with ⟨leftConsumes, _⟩
      rcases rightSpecified with ⟨rightConsumes, _⟩
      have leftNextExact : leftNext = left := by
        calc
          leftNext = left.advance 0 := leftConsumes.2.1
          _ = left := left.advance_zero
      have rightNextExact : rightNext = right := by
        calc
          rightNext = right.advance 0 := rightConsumes.2.1
          _ = right := right.advance_zero
      rw [leftNextExact, rightNextExact, ByteArray.extract_same, ByteArray.extract_same]
  | succ width induction =>
      rcases leftSpecified with ⟨leftConsumes, leftValue⟩
      rcases rightSpecified with ⟨rightConsumes, rightValue⟩
      have leftFits := leftConsumes.fits
      have rightFits := rightConsumes.fits
      have leftSourceOne : left.position + 1 ≤ left.bytes.size :=
        Nat.le_trans (by omega) leftConsumes.1.2
      have rightSourceOne : right.position + 1 ≤ right.bytes.size :=
        Nat.le_trans (by omega) rightConsumes.1.2
      have leftHeadBound := byteValue_lt_256 left.bytes left.position
      have rightHeadBound := byteValue_lt_256 right.bytes right.position
      have leftHeadValue : value % 256 = byteValue left.bytes left.position := by
        have exact := congrArg (fun number : Nat => number % 256) leftValue
        simpa [littleEndianValue_succ, Nat.add_mod, Nat.mul_mod,
          Nat.mod_eq_of_lt leftHeadBound] using exact
      have rightHeadValue : value % 256 = byteValue right.bytes right.position := by
        have exact := congrArg (fun number : Nat => number % 256) rightValue
        simpa [littleEndianValue_succ, Nat.add_mod, Nat.mul_mod,
          Nat.mod_eq_of_lt rightHeadBound] using exact
      have leftHeadActual : byteValue left.bytes left.position =
          left.bytes[left.position].toNat := by
        simp [byteValue, byteAt_eq_some_of_lt left.bytes left.position (by omega)]
      have rightHeadActual : byteValue right.bytes right.position =
          right.bytes[right.position].toNat := by
        simp [byteValue, byteAt_eq_some_of_lt right.bytes right.position (by omega)]
      have headsEqual : left.bytes[left.position] = right.bytes[right.position] := by
        apply UInt8.toNat_inj.mp
        rw [← leftHeadActual, ← rightHeadActual, ← leftHeadValue, ← rightHeadValue]
      let leftTail := left.advance 1
      let rightTail := right.advance 1
      have leftTailConsumes : leftTail.Consumes leftNext width := by
        refine ⟨?_, ?_, ?_⟩
        · constructor
          · dsimp [leftTail, Cursor.advance]
            omega
          · exact leftConsumes.1.2
        · calc
            leftNext = left.advance (width + 1) := leftConsumes.2.1
            _ = left.advance (1 + width) := by congr 1 <;> omega
            _ = (left.advance 1).advance width := (left.advance_add 1 width).symm
            _ = leftTail.advance width := by rfl
        · simpa [leftTail, Cursor.advance] using leftConsumes.2.2
      have rightTailConsumes : rightTail.Consumes rightNext width := by
        refine ⟨?_, ?_, ?_⟩
        · constructor
          · dsimp [rightTail, Cursor.advance]
            omega
          · exact rightConsumes.1.2
        · calc
            rightNext = right.advance (width + 1) := rightConsumes.2.1
            _ = right.advance (1 + width) := by congr 1 <;> omega
            _ = (right.advance 1).advance width := (right.advance_add 1 width).symm
            _ = rightTail.advance width := by rfl
        · simpa [rightTail, Cursor.advance] using rightConsumes.2.2
      have leftTailValue :
          value / 256 = littleEndianValue leftTail.bytes leftTail.position width := by
        have tailValue :
            value / 256 = littleEndianValue left.bytes (left.position + 1) width := by
          rw [leftValue, littleEndianValue_succ]
          rw [Nat.add_mul_div_left _ _ (by omega : 0 < 256),
            Nat.div_eq_of_lt leftHeadBound]
          simp
        simpa [leftTail, Cursor.advance] using tailValue
      have rightTailValue :
          value / 256 = littleEndianValue rightTail.bytes rightTail.position width := by
        have tailValue :
            value / 256 = littleEndianValue right.bytes (right.position + 1) width := by
          rw [rightValue, littleEndianValue_succ]
          rw [Nat.add_mul_div_left _ _ (by omega : 0 < 256),
            Nat.div_eq_of_lt rightHeadBound]
          simp
        simpa [rightTail, Cursor.advance] using tailValue
      have tailExact := induction leftTail leftNext rightTail rightNext (value / 256)
        ⟨leftTailConsumes, leftTailValue⟩ ⟨rightTailConsumes, rightTailValue⟩
      have leftEndpoint : leftNext.position = left.position + (width + 1) :=
        leftConsumes.position_eq
      have rightEndpoint : rightNext.position = right.position + (width + 1) :=
        rightConsumes.position_eq
      calc
        left.bytes.extract left.position leftNext.position =
            left.bytes.extract left.position (left.position + 1) ++
              left.bytes.extract (left.position + 1) leftNext.position :=
          ByteArray.extract_eq_extract_append_extract (left.position + 1) (by omega) (by
            rw [leftEndpoint]
            omega)
        _ = [left.bytes[left.position]].toByteArray ++
              left.bytes.extract (left.position + 1) leftNext.position := by
          rw [ByteArray.extract_add_one leftSourceOne]
        _ = [right.bytes[right.position]].toByteArray ++
              right.bytes.extract (right.position + 1) rightNext.position := by
          rw [headsEqual]
          simpa [leftTail, rightTail, Cursor.advance] using tailExact
        _ = right.bytes.extract right.position (right.position + 1) ++
              right.bytes.extract (right.position + 1) rightNext.position := by
          rw [← ByteArray.extract_add_one rightSourceOne]
        _ = right.bytes.extract right.position rightNext.position :=
          (ByteArray.extract_eq_extract_append_extract (right.position + 1) (by omega) (by
            rw [rightEndpoint]
            omega)).symm

/-- Re-encoding a specified little-endian field yields its exact consumed source bytes. -/
theorem appendLE_extract_of_spec {width : Nat} {cursor next : Cursor} {value : Nat}
    (specified : LESpec width cursor value next) :
    cursor.bytes.extract cursor.position next.position = appendLE ByteArray.empty width value := by
  have encoded := appendLE_spec ByteArray.empty width value (LESpec_value_range specified)
  have exact := LESpec_extract_unique width cursor next
    { bytes := appendLE ByteArray.empty width value
      position := ByteArray.empty.size
      limit := (appendLE ByteArray.empty width value).size }
    { bytes := appendLE ByteArray.empty width value
      position := ByteArray.empty.size + width
      limit := (appendLE ByteArray.empty width value).size }
    value specified encoded
  calc
    cursor.bytes.extract cursor.position next.position =
        (appendLE ByteArray.empty width value).extract 0 width := by
      simpa using exact
    _ = appendLE ByteArray.empty width value := by
      have size : (appendLE ByteArray.empty width value).size = width := by
        simpa using appendLE_size ByteArray.empty width value
      exact (congrArg
        (fun stop => (appendLE ByteArray.empty width value).extract 0 stop) size.symm).trans
        ByteArray.extract_zero_size

private theorem i64Bits_signedI64Value (bytes : ByteArray) (offset : Nat) :
    i64Bits (signedI64Value bytes offset) = littleEndianValue bytes offset 8 := by
  let word := littleEndianValue bytes offset 8
  have wordRange : word < 18_446_744_073_709_551_616 := by
    have range := littleEndianValue_in_range bytes offset 8
    unfold LEValueInRange at range
    change word < 18_446_744_073_709_551_616
    exact range
  have intRange : Int.ofNat word < (18_446_744_073_709_551_616 : Int) :=
    Int.ofNat_lt.mpr wordRange
  have intNonneg : 0 ≤ Int.ofNat word := Int.natCast_nonneg word
  change
    ((if word < 9_223_372_036_854_775_808 then
      Int.ofNat word
    else
      Int.ofNat word - 18_446_744_073_709_551_616) %
      18_446_744_073_709_551_616).toNat = word
  split
  · rw [Int.emod_eq_of_lt intNonneg intRange]
    simp
  · rw [Int.sub_emod_right, Int.emod_eq_of_lt intNonneg intRange]
    simp

/-- Re-encoding a specified signed i64 field yields its exact consumed source bytes. -/
theorem appendI64_extract_of_spec {cursor next : Cursor} {value : Int}
    (specified : I64Spec cursor value next) :
    cursor.bytes.extract cursor.position next.position = appendI64 ByteArray.empty value := by
  let word := littleEndianValue cursor.bytes cursor.position 8
  have wordSpecified : LESpec 8 cursor word next := ⟨specified.1, rfl⟩
  have wordBits : i64Bits value = word := by
    rw [specified.2]
    simpa [word] using i64Bits_signedI64Value cursor.bytes cursor.position
  calc
    cursor.bytes.extract cursor.position next.position = appendLE ByteArray.empty 8 word :=
      appendLE_extract_of_spec wordSpecified
    _ = appendLE ByteArray.empty 8 (i64Bits value) := by rw [wordBits]
    _ = appendI64 ByteArray.empty value := rfl

private theorem appendLE_tagged_extract_of_spec (cursor next : Cursor) (value tag payloadWidth : Nat)
    (consumes : cursor.Consumes next (1 + payloadWidth))
    (tagValue : littleEndianValue cursor.bytes cursor.position 1 = tag)
    (payloadValue :
      littleEndianValue cursor.bytes (cursor.position + 1) payloadWidth = value) :
    cursor.bytes.extract cursor.position next.position =
      appendLE ByteArray.empty 1 tag ++ appendLE ByteArray.empty payloadWidth value := by
  let afterTag := cursor.advance 1
  have tagConsumes : cursor.Consumes afterTag 1 := by
    refine ⟨consumes.1, rfl, ?_⟩
    have allFits := consumes.fits
    dsimp [afterTag, Cursor.advance]
    omega
  have payloadConsumes : afterTag.Consumes next payloadWidth := by
    refine ⟨tagConsumes.valid, ?_, ?_⟩
    · calc
        next = cursor.advance (1 + payloadWidth) := consumes.2.1
        _ = (cursor.advance 1).advance payloadWidth :=
          (cursor.advance_add 1 payloadWidth).symm
        _ = afterTag.advance payloadWidth := by rfl
    · simpa [afterTag, Cursor.advance] using consumes.2.2
  have tagExtract := appendLE_extract_of_spec
    (cursor := cursor) (next := afterTag) (value := tag)
    ⟨tagConsumes, tagValue.symm⟩
  have payloadExtract := appendLE_extract_of_spec
    (cursor := afterTag) (next := next) (value := value)
    ⟨payloadConsumes, by simpa [afterTag, Cursor.advance] using payloadValue.symm⟩
  calc
    cursor.bytes.extract cursor.position next.position =
        cursor.bytes.extract cursor.position afterTag.position ++
          cursor.bytes.extract afterTag.position next.position :=
      ByteArray.extract_eq_extract_append_extract afterTag.position (by
        dsimp [afterTag, Cursor.advance]
        omega) (by
          rw [consumes.position_eq]
          dsimp [afterTag, Cursor.advance]
          omega)
    _ = appendLE ByteArray.empty 1 tag ++ appendLE ByteArray.empty payloadWidth value := by
      rw [tagExtract]
      simpa [afterTag, Cursor.advance] using payloadExtract

/-- Re-encoding a specified canonical CompactSize field yields its exact consumed source bytes. -/
theorem appendCompactSize64_extract_of_spec {cursor next : Cursor} {value : Nat}
    (specified : CompactSize64Spec cursor value next) :
    cursor.bytes.extract cursor.position next.position =
      appendCompactSize64 ByteArray.empty value := by
  rcases specified with ⟨width, canonical, consumes⟩
  rcases compactSizeWidth_cases value with widthOne | widthThree | widthFive | widthNine
  · have widthExact : width = 1 := canonical.1.trans widthOne
    subst width
    simp only [CanonicalCompactSize64] at canonical
    rcases canonical with ⟨_, _, small, valueExact⟩
    calc
      cursor.bytes.extract cursor.position next.position =
          appendLE ByteArray.empty 1 value :=
        appendLE_extract_of_spec ⟨consumes, valueExact.symm⟩
      _ = appendCompactSize64 ByteArray.empty value := by
        simp [appendCompactSize64, small]
  · have widthExact : width = 3 := canonical.1.trans widthThree
    subst width
    simp only [CanonicalCompactSize64] at canonical
    rcases canonical with ⟨_, _, minimum, maximum, tagValue, payloadValue⟩
    have extracted := appendLE_tagged_extract_of_spec cursor next value 253 2
      (by simpa using consumes) tagValue payloadValue
    have notTiny : ¬ value ≤ 252 := by omega
    calc
      cursor.bytes.extract cursor.position next.position =
          appendLE ByteArray.empty 1 253 ++ appendLE ByteArray.empty 2 value := extracted
      _ = appendLE (appendLE ByteArray.empty 1 253) 2 value :=
        (appendLE_prefix (appendLE ByteArray.empty 1 253) 2 value).symm
      _ = appendCompactSize64 ByteArray.empty value := by
        simp [appendCompactSize64, notTiny, maximum]
  · have widthExact : width = 5 := canonical.1.trans widthFive
    subst width
    simp only [CanonicalCompactSize64] at canonical
    rcases canonical with ⟨_, _, minimum, maximum, tagValue, payloadValue⟩
    have extracted := appendLE_tagged_extract_of_spec cursor next value 254 4
      (by simpa using consumes) tagValue payloadValue
    have notTiny : ¬ value ≤ 252 := by omega
    have notShort : ¬ value ≤ 65_535 := by omega
    calc
      cursor.bytes.extract cursor.position next.position =
          appendLE ByteArray.empty 1 254 ++ appendLE ByteArray.empty 4 value := extracted
      _ = appendLE (appendLE ByteArray.empty 1 254) 4 value :=
        (appendLE_prefix (appendLE ByteArray.empty 1 254) 4 value).symm
      _ = appendCompactSize64 ByteArray.empty value := by
        simp [appendCompactSize64, notTiny, notShort, maximum]
  · have widthExact : width = 9 := canonical.1.trans widthNine
    subst width
    simp only [CanonicalCompactSize64] at canonical
    rcases canonical with ⟨_, _, minimum, maximum, tagValue, payloadValue⟩
    have extracted := appendLE_tagged_extract_of_spec cursor next value 255 8
      (by simpa using consumes) tagValue payloadValue
    have notTiny : ¬ value ≤ 252 := by omega
    have notShort : ¬ value ≤ 65_535 := by omega
    have notMedium : ¬ value ≤ 4_294_967_295 := by omega
    calc
      cursor.bytes.extract cursor.position next.position =
          appendLE ByteArray.empty 1 255 ++ appendLE ByteArray.empty 8 value := extracted
      _ = appendLE (appendLE ByteArray.empty 1 255) 8 value :=
        (appendLE_prefix (appendLE ByteArray.empty 1 255) 8 value).symm
      _ = appendCompactSize64 ByteArray.empty value := by
        simp [appendCompactSize64, notTiny, notShort, notMedium]

/-- Canonical full-u64 CompactSize relations retain their explicit u64 bound. -/
theorem CompactSize64Spec_value_range {cursor next : Cursor} {value : Nat}
    (specified : CompactSize64Spec cursor value next) : value ≤ maxCompactSize64 := by
  unfold maxCompactSize64
  rcases specified with ⟨width, canonical, _⟩
  rcases compactSizeWidth_cases value with widthOne | widthThree | widthFive | widthNine
  · have widthExact : width = 1 := canonical.1.trans widthOne
    subst width
    simp only [CanonicalCompactSize64] at canonical
    omega
  · have widthExact : width = 3 := canonical.1.trans widthThree
    subst width
    simp only [CanonicalCompactSize64] at canonical
    omega
  · have widthExact : width = 5 := canonical.1.trans widthFive
    subst width
    simp only [CanonicalCompactSize64] at canonical
    omega
  · have widthExact : width = 9 := canonical.1.trans widthNine
    subst width
    simp only [CanonicalCompactSize64, maxCompactSize64] at canonical
    omega

/-- Equal byte contents at corresponding offsets give the same unsigned value;
this statement does not equate backing arrays or absolute offsets. -/
theorem littleEndianValue_agree (left right : ByteArray) (first second width : Nat)
    (same : ∀ i, i < width → byteAt left (first + i) = byteAt right (second + i)) :
    littleEndianValue left first width = littleEndianValue right second width := by
  induction width generalizing first second with
  | zero => rfl
  | succ width ih =>
      have head := same 0 (by omega)
      simp only [Nat.add_zero] at head
      have tail := ih (first + 1) (second + 1) (fun i before => by
        simpa only [Nat.add_assoc] using same (1 + i) (by omega))
      rw [littleEndianValue_succ, littleEndianValue_succ, tail]
      simp only [byteValue, head]

/-- An unsigned field is unchanged when its exact bytes are placed in another
valid, sufficiently wide bounded view. The new cursor retains that view. -/
theorem LESpec.relink {width value : Nat} {left leftNext right : Cursor}
    (source : LESpec width left value leftNext) (valid : right.Valid)
    (fits : right.position + width ≤ right.limit)
    (same : ∀ i, i < width → byteAt left.bytes (left.position + i) = byteAt right.bytes (right.position + i)) :
    LESpec width right value (right.advance width) :=
  ⟨⟨valid, rfl, fits⟩, source.2.trans (littleEndianValue_agree _ _ _ _ _ same)⟩

/-- Signed interpretation is also local to its exact eight bytes. -/
theorem I64Spec.relink {value : Int} {left leftNext right : Cursor}
    (source : I64Spec left value leftNext) (valid : right.Valid)
    (fits : right.position + 8 ≤ right.limit)
    (same : ∀ i, i < 8 → byteAt left.bytes (left.position + i) = byteAt right.bytes (right.position + i)) :
    I64Spec right value (right.advance 8) := by
  refine ⟨⟨valid, rfl, fits⟩, ?_⟩
  rw [source.2, signedI64Value, signedI64Value, littleEndianValue_agree _ _ _ _ _ same]

/-- CompactSize needs agreement on precisely its canonical field width, not on
any bytes before its tag or following its payload. -/
theorem CompactSize64Spec.relink {value : Nat} {left leftNext right : Cursor}
    (source : CompactSize64Spec left value leftNext) (valid : right.Valid)
    (fits : right.position + compactSizeWidth value ≤ right.limit)
    (same : ∀ i, i < compactSizeWidth value →
      byteAt left.bytes (left.position + i) = byteAt right.bytes (right.position + i)) :
    CompactSize64Spec right value (right.advance (compactSizeWidth value)) := by
  rcases source with ⟨width, ⟨canonical, _, pattern⟩, _⟩
  rw [← canonical] at fits same ⊢
  refine ⟨width, ⟨canonical, Nat.le_trans fits valid.2, ?_⟩, ⟨valid, rfl, fits⟩⟩
  have head (wide : 1 ≤ width) := littleEndianValue_agree left.bytes right.bytes left.position right.position 1
    (fun i n => same i (by omega))
  have payload (n : Nat) (wide : n + 1 ≤ width) :=
    littleEndianValue_agree left.bytes right.bytes (left.position + 1) (right.position + 1) n
      (fun i h => by simpa only [Nat.add_assoc] using same (1 + i) (by omega))
  have cases : width = 1 ∨ width = 3 ∨ width = 5 ∨ width = 9 := by
    rw [canonical]
    unfold compactSizeWidth
    by_cases tiny : value ≤ 252
    · simp [tiny]
    · by_cases short : value ≤ 65_535
      · simp [tiny, short]
      · by_cases medium : value ≤ 4_294_967_295 <;> simp [tiny, short, medium]
  rcases cases with rfl | rfl | rfl | rfl
  · rcases pattern with ⟨small, tag⟩
    exact ⟨small, (head (by decide)).symm.trans tag⟩
  · rcases pattern with ⟨low, high, tag, number⟩
    exact ⟨low, high, (head (by decide)).symm.trans tag, (payload 2 (by decide)).symm.trans number⟩
  · rcases pattern with ⟨low, high, tag, number⟩
    exact ⟨low, high, (head (by decide)).symm.trans tag, (payload 4 (by decide)).symm.trans number⟩
  · rcases pattern with ⟨low, high, tag, number⟩
    exact ⟨low, high, (head (by decide)).symm.trans tag, (payload 8 (by decide)).symm.trans number⟩

/-- A first appended field retains its specification after another field extends the view. -/
private theorem appendLE_spec_relink_appendLE (out : ByteArray)
    (width value nextWidth nextValue : Nat) (bounded : value < 256 ^ width) :
    LESpec width
      { bytes := appendLE (appendLE out width value) nextWidth nextValue
        position := out.size
        limit := (appendLE (appendLE out width value) nextWidth nextValue).size }
      value
      { bytes := appendLE (appendLE out width value) nextWidth nextValue
        position := out.size + width
        limit := (appendLE (appendLE out width value) nextWidth nextValue).size } := by
  apply LESpec.relink (appendLE_spec out width value bounded)
  · refine ⟨?_, Nat.le_refl _⟩
    change out.size ≤ (appendLE (appendLE out width value) nextWidth nextValue).size
    rw [appendLE_size, appendLE_size]
    omega
  · change out.size + width ≤ (appendLE (appendLE out width value) nextWidth nextValue).size
    rw [appendLE_size, appendLE_size]
    omega
  · intro index within
    symm
    apply byteAt_appendLE_prefix
    change out.size + index < (appendLE out width value).size
    rw [appendLE_size]
    omega

/-- A bounded value appended in CompactSize form satisfies the independent
canonical relation at the output boundary. -/
theorem appendCompactSize64_spec (out : ByteArray) (value : Nat)
    (bounded : value ≤ maxCompactSize64) :
    CompactSize64Spec
      { bytes := appendCompactSize64 out value
        position := out.size
        limit := (appendCompactSize64 out value).size }
      value
      { bytes := appendCompactSize64 out value
        position := out.size + compactSizeWidth value
        limit := (appendCompactSize64 out value).size } := by
  unfold appendCompactSize64
  split
  · rename_i tiny
    have field : LESpec 1
        { bytes := appendLE out 1 value
          position := out.size
          limit := (appendLE out 1 value).size }
        value
        { bytes := appendLE out 1 value
          position := out.size + 1
          limit := (appendLE out 1 value).size } :=
      appendLE_spec out 1 value (by omega)
    refine ⟨1, ?_, ?_⟩
    · refine ⟨by simp [compactSizeWidth, tiny], ?_, tiny, field.2.symm⟩
      change out.size + 1 ≤ (appendLE out 1 value).size
      rw [appendLE_size]
      omega
    · simpa [compactSizeWidth, tiny] using field.1
  · rename_i tiny
    split
    · rename_i short
      have tag : LESpec 1
          { bytes := appendLE (appendLE out 1 253) 2 value
            position := out.size
            limit := (appendLE (appendLE out 1 253) 2 value).size }
          253
          { bytes := appendLE (appendLE out 1 253) 2 value
            position := out.size + 1
            limit := (appendLE (appendLE out 1 253) 2 value).size } :=
        appendLE_spec_relink_appendLE out 1 253 2 value (by omega)
      have payload : LESpec 2
          { bytes := appendLE (appendLE out 1 253) 2 value
            position := (appendLE out 1 253).size
            limit := (appendLE (appendLE out 1 253) 2 value).size }
          value
          { bytes := appendLE (appendLE out 1 253) 2 value
            position := (appendLE out 1 253).size + 2
            limit := (appendLE (appendLE out 1 253) 2 value).size } :=
        appendLE_spec (appendLE out 1 253) 2 value (by omega)
      refine ⟨3, ?_, ?_⟩
      · refine ⟨by simp [compactSizeWidth, tiny, short], ?_, ?_, short,
          tag.2.symm, ?_⟩
        · change out.size + 3 ≤ (appendLE (appendLE out 1 253) 2 value).size
          rw [appendLE_size, appendLE_size]
          omega
        · omega
        · simpa only [appendLE_size] using payload.2.symm
      · refine ⟨?_, ?_, ?_⟩
        · constructor
          · rw [appendLE_size, appendLE_size]
            change out.size ≤ out.size + 1 + 2
            omega
          · exact Nat.le_refl _
        · simp [Cursor.advance, compactSizeWidth, tiny, short]
        · rw [appendLE_size, appendLE_size]
          change out.size + compactSizeWidth value ≤ out.size + 1 + 2
          simp [compactSizeWidth, tiny, short]
    · rename_i short
      split
      · rename_i medium
        have tag : LESpec 1
            { bytes := appendLE (appendLE out 1 254) 4 value
              position := out.size
              limit := (appendLE (appendLE out 1 254) 4 value).size }
            254
            { bytes := appendLE (appendLE out 1 254) 4 value
              position := out.size + 1
              limit := (appendLE (appendLE out 1 254) 4 value).size } :=
          appendLE_spec_relink_appendLE out 1 254 4 value (by omega)
        have payload : LESpec 4
            { bytes := appendLE (appendLE out 1 254) 4 value
              position := (appendLE out 1 254).size
              limit := (appendLE (appendLE out 1 254) 4 value).size }
            value
            { bytes := appendLE (appendLE out 1 254) 4 value
              position := (appendLE out 1 254).size + 4
              limit := (appendLE (appendLE out 1 254) 4 value).size } :=
          appendLE_spec (appendLE out 1 254) 4 value (by omega)
        refine ⟨5, ?_, ?_⟩
        · refine ⟨by simp [compactSizeWidth, tiny, short, medium], ?_, ?_, medium,
            tag.2.symm, ?_⟩
          · change out.size + 5 ≤ (appendLE (appendLE out 1 254) 4 value).size
            rw [appendLE_size, appendLE_size]
            omega
          · omega
          · simpa only [appendLE_size] using payload.2.symm
        · refine ⟨?_, ?_, ?_⟩
          · constructor
            · rw [appendLE_size, appendLE_size]
              change out.size ≤ out.size + 1 + 4
              omega
            · exact Nat.le_refl _
          · simp [Cursor.advance, compactSizeWidth, tiny, short, medium]
          · rw [appendLE_size, appendLE_size]
            change out.size + compactSizeWidth value ≤ out.size + 1 + 4
            simp [compactSizeWidth, tiny, short, medium]
      · rename_i medium
        have tag : LESpec 1
            { bytes := appendLE (appendLE out 1 255) 8 value
              position := out.size
              limit := (appendLE (appendLE out 1 255) 8 value).size }
            255
            { bytes := appendLE (appendLE out 1 255) 8 value
              position := out.size + 1
              limit := (appendLE (appendLE out 1 255) 8 value).size } :=
          appendLE_spec_relink_appendLE out 1 255 8 value (by omega)
        have payload : LESpec 8
            { bytes := appendLE (appendLE out 1 255) 8 value
              position := (appendLE out 1 255).size
              limit := (appendLE (appendLE out 1 255) 8 value).size }
            value
            { bytes := appendLE (appendLE out 1 255) 8 value
              position := (appendLE out 1 255).size + 8
              limit := (appendLE (appendLE out 1 255) 8 value).size } :=
          appendLE_spec (appendLE out 1 255) 8 value (by
            unfold maxCompactSize64 at bounded
            omega)
        refine ⟨9, ?_, ?_⟩
        · refine ⟨by simp [compactSizeWidth, tiny, short, medium], ?_, ?_, bounded,
            tag.2.symm, ?_⟩
          · change out.size + 9 ≤ (appendLE (appendLE out 1 255) 8 value).size
            rw [appendLE_size, appendLE_size]
            omega
          · omega
          · simpa only [appendLE_size] using payload.2.symm
        · refine ⟨?_, ?_, ?_⟩
          · constructor
            · rw [appendLE_size, appendLE_size]
              change out.size ≤ out.size + 1 + 8
              omega
            · exact Nat.le_refl _
          · simp [Cursor.advance, compactSizeWidth, tiny, short, medium]
          · rw [appendLE_size, appendLE_size]
            change out.size + compactSizeWidth value ≤ out.size + 1 + 8
            simp [compactSizeWidth, tiny, short, medium]

/-- Reading a bounded CompactSize value immediately after appending it recovers
the value and its exact minimal-width endpoint. -/
theorem readCompactSize64_appendCompactSize64 (out : ByteArray) (value : Nat)
    (bounded : value ≤ maxCompactSize64) :
    readCompactSize64
      { bytes := appendCompactSize64 out value
        position := out.size
        limit := (appendCompactSize64 out value).size } =
      .ok (value,
        { bytes := appendCompactSize64 out value
          position := out.size + compactSizeWidth value
          limit := (appendCompactSize64 out value).size }) :=
  (readCompactSize64_iff
    { bytes := appendCompactSize64 out value
      position := out.size
      limit := (appendCompactSize64 out value).size }
    value
    { bytes := appendCompactSize64 out value
      position := out.size + compactSizeWidth value
      limit := (appendCompactSize64 out value).size }).mpr
    (appendCompactSize64_spec out value bounded)

/-- Appending a suffix preserves every byte of the preceding prefix. -/
theorem byteAt_append_prefix (before suffix : ByteArray) (index : Nat)
    (within : index < before.size) :
    byteAt (before ++ suffix) index = byteAt before index := by
  have appendedWithin : index < (before ++ suffix).size := by
    simp only [ByteArray.size_append]
    omega
  rw [byteAt_eq_some_of_lt _ _ appendedWithin, byteAt_eq_some_of_lt _ _ within]
  congr 1
  rw [ByteArray.getElem_append_left (hlt := within)]

/-- A canonical CompactSize field remains valid when an opaque suffix follows
it in the same bounded view. -/
theorem appendCompactSize64_spec_with_suffix (out : ByteArray) (value : Nat)
    (suffix : ByteArray) (bounded : value ≤ maxCompactSize64) :
    CompactSize64Spec
      { bytes := appendCompactSize64 out value ++ suffix
        position := out.size
        limit := (appendCompactSize64 out value).size + suffix.size }
      value
      { bytes := appendCompactSize64 out value ++ suffix
        position := out.size + compactSizeWidth value
        limit := (appendCompactSize64 out value).size + suffix.size } := by
  let bytes := appendCompactSize64 out value ++ suffix
  let c : Cursor := ⟨bytes, out.size, (appendCompactSize64 out value).size + suffix.size⟩
  have valid : c.Valid := by
    constructor
    · show out.size ≤ (appendCompactSize64 out value).size + suffix.size
      rw [appendCompactSize64_size]
      omega
    · simp [c, bytes]
  have fits : c.position + compactSizeWidth value ≤ c.limit := by
    show out.size + compactSizeWidth value ≤ (appendCompactSize64 out value).size + suffix.size
    rw [appendCompactSize64_size]
    omega
  exact CompactSize64Spec.relink (appendCompactSize64_spec out value bounded) valid fits (fun i hi => by
    symm
    apply byteAt_append_prefix
    change out.size + i < (appendCompactSize64 out value).size
    rw [appendCompactSize64_size]
    omega)

private theorem i64Bits_cast (value : Int) :
    (i64Bits value : Int) = value % 18_446_744_073_709_551_616 :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))

private theorem i64Bits_le_width (value : Int) : i64Bits value < 256 ^ 8 := by
  apply Int.ofNat_lt.mp
  change (i64Bits value : Int) < 18_446_744_073_709_551_616
  rw [i64Bits_cast]
  exact Int.emod_lt_of_pos _ (by decide)

private theorem signedI64FromWord_i64Bits (value : Int) (bounded : I64InRange value) :
    signedI64FromWord (i64Bits value) = value := by
  rcases bounded with ⟨low, high⟩
  change (-9_223_372_036_854_775_808 : Int) ≤ value at low
  change value ≤ (9_223_372_036_854_775_807 : Int) at high
  by_cases nonnegative : 0 ≤ value
  · have raw : (i64Bits value : Int) = value := by
      rw [i64Bits_cast, Int.emod_eq_of_lt nonnegative (by omega)]
    have short : i64Bits value < 9_223_372_036_854_775_808 := by
      apply Int.ofNat_lt.mp
      change (i64Bits value : Int) < 9_223_372_036_854_775_808
      rw [raw]
      omega
    simpa only [signedI64FromWord, ite_eq_left short, Int.ofNat_eq_natCast] using raw
  · have expanded : (value + 18_446_744_073_709_551_616) % 18_446_744_073_709_551_616 =
        value + 18_446_744_073_709_551_616 :=
      Int.emod_eq_of_lt (by omega) (by omega)
    have raw : (i64Bits value : Int) = value + 18_446_744_073_709_551_616 := by
      rw [i64Bits_cast]
      exact (Int.add_emod_right value _).symm.trans expanded
    have notShort : ¬ i64Bits value < 9_223_372_036_854_775_808 := by
      intro shorter
      have smaller : (i64Bits value : Int) < 9_223_372_036_854_775_808 := Int.ofNat_lt.mpr shorter
      rw [raw] at smaller
      omega
    simp only [signedI64FromWord, ite_eq_right notShort, Int.ofNat_eq_natCast, raw]
    omega

/-- A signed-i64 write appends exactly eight bytes. -/
theorem appendI64_size (out : ByteArray) (value : Int) :
    (appendI64 out value).size = out.size + 8 :=
  appendLE_size out 8 (i64Bits value)

/-- Appending a representable signed value satisfies the independent i64 relation. -/
theorem appendI64_spec (out : ByteArray) (value : Int) (bounded : I64InRange value) :
    let bytes := appendI64 out value
    I64Spec ⟨bytes, out.size, bytes.size⟩ value ⟨bytes, out.size + 8, bytes.size⟩ := by
  dsimp only
  have word := appendLE_spec out 8 (i64Bits value) (i64Bits_le_width value)
  refine ⟨word.1, ?_⟩
  change value = signedI64Value (appendLE out 8 (i64Bits value)) out.size
  have actual : littleEndianValue (appendLE out 8 (i64Bits value)) out.size 8 = i64Bits value := word.2.symm
  unfold signedI64Value
  rw [actual]
  exact (signedI64FromWord_i64Bits value bounded).symm

/-- Reading immediately after an arbitrary prefix recovers the appended i64. -/
theorem readI64_appendI64 (out : ByteArray) (value : Int) (bounded : I64InRange value) :
    let bytes := appendI64 out value
    readI64 ⟨bytes, out.size, bytes.size⟩ = .ok (value, ⟨bytes, out.size + 8, bytes.size⟩) := by
  dsimp only
  exact (readI64_iff _ _ _).2 (appendI64_spec out value bounded)

end Zcash.Encoding.Fields

