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
      next.position = cursor.position + width := by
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
        refine ⟨1, ?_, tagBytes, tagLimit, tagPosition⟩
        simp only [CanonicalCompactSize64]
        have widthExact : 1 = compactSizeWidth tag := by
          simp [compactSizeWidth, small]
        exact ⟨widthExact, Nat.le_trans tagWithin cursorValid.2, small, tagExact.symm⟩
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
                  refine ⟨3, ?_, ?_, ?_, ?_⟩
                  · simp only [CanonicalCompactSize64]
                    have notTiny : ¬ payload ≤ 252 := by omega
                    have widthExact : 3 = compactSizeWidth payload := by
                      simp [compactSizeWidth, notTiny, maximum]
                    exact ⟨widthExact, Nat.le_trans sourceWithin cursorValid.2, minimum, maximum,
                      tagExact.symm.trans is253, payloadSourceExact⟩
                  · exact payloadBytes.trans tagBytes
                  · exact payloadLimit.trans tagLimit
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
                    refine ⟨5, ?_, ?_, ?_, ?_⟩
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
                      refine ⟨9, ?_, ?_, ?_, ?_⟩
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
                    · simp [readCompactSize64, tagDecoded, is255,
                        payloadDecoded, minimum, maximum] at decoded
                  · simp [readCompactSize64, tagDecoded, is255,
                      payloadDecoded, minimum] at decoded
            · simp [readCompactSize64, tagDecoded, small, is253, is254, is255] at decoded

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
          ⟨width, canonical, _, _, _⟩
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
          ⟨width, canonical, bytesExact, limitExact, positionExact⟩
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
                  · have consumed :
                      { afterLength with position := afterLength.position + scriptLength } = scriptNext := by
                        simpa [consume, lengthCursorValid, scriptAvailable] using scriptDecoded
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

end Zcash.Encoding.Fields
