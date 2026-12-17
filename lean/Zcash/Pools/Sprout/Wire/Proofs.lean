module

public import Lean.Elab.Tactic.Omega
public import Zcash.Encoding.Fields.CompositionProofs
public import Zcash.Encoding.Words.Proofs
public import Zcash.Pools.Sprout.Wire.Exec

@[expose] public section

namespace Zcash.Pools.Sprout.Wire

open Zcash.Encoding.Fields
open Zcash.Encoding.Words
open Zcash.Types

attribute [local simp] bind pure Functor.map Except.bind Except.map Except.pure

/-- The executable uint64 reader agrees with its independently stated raw-word
relation. -/
theorem readUInt64_iff (cursor : Cursor) (value : UInt64) (next : Cursor) :
    readUInt64 cursor = .ok (value, next) ↔ UInt64WireSpec cursor value next := by
  constructor
  · intro decoded
    cases field : readLE 8 cursor with
    | error error => simp [readUInt64, field] at decoded
    | ok result =>
        rcases result with ⟨raw, afterField⟩
        have same : (UInt64.ofNat raw, afterField) = (value, next) := by
          simpa [readUInt64, field] using decoded
        obtain ⟨valueEq, nextEq⟩ := Prod.mk.inj same
        subst value
        subst next
        exact ⟨raw, (readLE_iff 8 cursor raw afterField).mp field, rfl⟩
  · rintro ⟨raw, specified, valueEq⟩
    subst value
    have decoded : readLE 8 cursor = .ok (raw, next) :=
      (readLE_iff 8 cursor raw next).mpr specified
    simp [readUInt64, decoded]

/-- The typed raw word remains its direct little-endian natural value. -/
theorem UInt64WireSpec.raw_eq_toNat {cursor : Cursor} {value : UInt64} {next : Cursor}
    (specified : UInt64WireSpec cursor value next) :
    ∃ raw, LESpec 8 cursor raw next ∧ value.toNat = raw := by
  rcases specified with ⟨raw, rawSpec, valueEq⟩
  subst value
  refine ⟨raw, rawSpec, ?_⟩
  apply UInt64.toNat_ofNat_of_lt
  change raw < 256 ^ 8
  exact LESpec_value_range rawSpec

/-- A raw uint64 source field has precisely eight canonical re-encoding bytes. -/
theorem UInt64WireSpec.source_extract {cursor : Cursor} {value : UInt64} {next : Cursor}
    (specified : UInt64WireSpec cursor value next) :
    cursor.bytes.extract cursor.position next.position = appendUInt64 ByteArray.empty value := by
  rcases specified.raw_eq_toNat with ⟨raw, rawSpec, rawEq⟩
  change cursor.bytes.extract cursor.position next.position = appendLE ByteArray.empty 8 value.toNat
  rw [rawEq]
  exact appendLE_extract_of_spec rawSpec

/-- All ordered JoinSplit fields compose to the fixed 1802-byte raw record. -/
theorem ViewWireSpec.consumes {cursor : Cursor} {view : View} {next : Cursor}
    (specified : ViewWireSpec cursor view next) : cursor.Consumes next wireBytes := by
  rcases specified with ⟨spanStart, spanStop, afterOld, afterNew, afterAnchor,
    afterNullifier0, afterNullifier1, afterCommitment0, afterCommitment1,
    afterEphemeral, afterRandom, afterMac0, afterMac1, afterProof, afterCiphertext0,
    old, new, anchor, nullifier0, nullifier1, commitment0, commitment1, ephemeral,
    random, mac0, mac1, proof, ciphertext0, ciphertext1⟩
  rcases old with ⟨oldRaw, oldLE, oldEq⟩
  rcases new with ⟨newRaw, newLE, newEq⟩
  rcases anchor with ⟨anchorRaw, anchorLE, anchorEq⟩
  rcases nullifier0 with ⟨nullifier0Raw, nullifier0LE, nullifier0Eq⟩
  rcases nullifier1 with ⟨nullifier1Raw, nullifier1LE, nullifier1Eq⟩
  rcases commitment0 with ⟨commitment0Raw, commitment0LE, commitment0Eq⟩
  rcases commitment1 with ⟨commitment1Raw, commitment1LE, commitment1Eq⟩
  rcases ephemeral with ⟨ephemeralRaw, ephemeralLE, ephemeralEq⟩
  rcases random with ⟨randomRaw, randomLE, randomEq⟩
  rcases mac0 with ⟨mac0Raw, mac0LE, mac0Eq⟩
  rcases mac1 with ⟨mac1Raw, mac1LE, mac1Eq⟩
  have throughNew := Cursor.Consumes.trans oldLE.1 newLE.1
  have throughAnchor := Cursor.Consumes.trans throughNew anchorLE.1
  have throughNullifier0 := Cursor.Consumes.trans throughAnchor nullifier0LE.1
  have throughNullifier1 := Cursor.Consumes.trans throughNullifier0 nullifier1LE.1
  have throughCommitment0 := Cursor.Consumes.trans throughNullifier1 commitment0LE.1
  have throughCommitment1 := Cursor.Consumes.trans throughCommitment0 commitment1LE.1
  have throughEphemeral := Cursor.Consumes.trans throughCommitment1 ephemeralLE.1
  have throughRandom := Cursor.Consumes.trans throughEphemeral randomLE.1
  have throughMac0 := Cursor.Consumes.trans throughRandom mac0LE.1
  have throughMac1 := Cursor.Consumes.trans throughMac0 mac1LE.1
  have throughProof := Cursor.Consumes.trans throughMac1 proof.1
  have throughCiphertext0 := Cursor.Consumes.trans throughProof ciphertext0.1
  have consumed := Cursor.Consumes.trans throughCiphertext0 ciphertext1.1
  simpa [wireBytes, proofBytes, ciphertextBytes] using consumed

/-- A raw JoinSplit always advances by its fixed serialized width. -/
theorem elementMinimum : ElementMinimum wireBytes ViewWireSpec := by
  intro cursor view next specified
  have consumed := specified.consumes
  refine ⟨consumed.1, consumed.bytes_eq, consumed.limit_eq, ?_, consumed.2.2⟩
  rw [consumed.position_eq]
  omega

/-- Every independent grammar instance establishes all derived fixed offsets. -/
theorem ViewWireSpec.fixedOffsets {cursor : Cursor} {view : View} {next : Cursor}
    (specified : ViewWireSpec cursor view next) :
    view.proofSpan.start = cursor.position + 304 ∧
    view.proofSpan.stop = cursor.position + 600 ∧
    view.firstCiphertextSpan.start = cursor.position + 600 ∧
    view.firstCiphertextSpan.stop = cursor.position + 1201 ∧
    view.secondCiphertextSpan.start = cursor.position + 1201 ∧
    view.secondCiphertextSpan.stop = next.position := by
  have consumed := specified.consumes
  rcases specified with ⟨spanStart, spanStop, afterOld, afterNew, afterAnchor,
    afterNullifier0, afterNullifier1, afterCommitment0, afterCommitment1,
    afterEphemeral, afterRandom, afterMac0, afterMac1, afterProof, afterCiphertext0,
    old, new, anchor, nullifier0, nullifier1, commitment0, commitment1, ephemeral,
    random, mac0, mac1, proof, ciphertext0, ciphertext1⟩
  rcases old with ⟨oldRaw, oldLE, oldEq⟩
  rcases new with ⟨newRaw, newLE, newEq⟩
  rcases anchor with ⟨anchorRaw, anchorLE, anchorEq⟩
  rcases nullifier0 with ⟨nullifier0Raw, nullifier0LE, nullifier0Eq⟩
  rcases nullifier1 with ⟨nullifier1Raw, nullifier1LE, nullifier1Eq⟩
  rcases commitment0 with ⟨commitment0Raw, commitment0LE, commitment0Eq⟩
  rcases commitment1 with ⟨commitment1Raw, commitment1LE, commitment1Eq⟩
  rcases ephemeral with ⟨ephemeralRaw, ephemeralLE, ephemeralEq⟩
  rcases random with ⟨randomRaw, randomLE, randomEq⟩
  rcases mac0 with ⟨mac0Raw, mac0LE, mac0Eq⟩
  rcases mac1 with ⟨mac1Raw, mac1LE, mac1Eq⟩
  rcases proof with ⟨proofConsumes, proofStart, proofStop⟩
  rcases ciphertext0 with ⟨ciphertext0Consumes, ciphertext0Start, ciphertext0Stop⟩
  rcases ciphertext1 with ⟨ciphertext1Consumes, ciphertext1Start, ciphertext1Stop⟩
  have oldPosition := oldLE.1.position_eq
  have newPosition := newLE.1.position_eq
  have anchorPosition := anchorLE.1.position_eq
  have nullifier0Position := nullifier0LE.1.position_eq
  have nullifier1Position := nullifier1LE.1.position_eq
  have commitment0Position := commitment0LE.1.position_eq
  have commitment1Position := commitment1LE.1.position_eq
  have ephemeralPosition := ephemeralLE.1.position_eq
  have randomPosition := randomLE.1.position_eq
  have mac0Position := mac0LE.1.position_eq
  have mac1Position := mac1LE.1.position_eq
  have proofPosition := proofConsumes.position_eq
  have ciphertext0Position := ciphertext0Consumes.position_eq
  have ciphertext1Position := ciphertext1Consumes.position_eq
  simp [proofBytes, ciphertextBytes] at proofPosition ciphertext0Position ciphertext1Position
  unfold View.proofSpan View.firstCiphertextSpan View.secondCiphertextSpan
  simp only
  omega

/-- A specified raw JoinSplit has the exact fixed whole-record span. -/
theorem ViewWireSpec.span_length {cursor : Cursor} {view : View} {next : Cursor}
    (specified : ViewWireSpec cursor view next) : view.span.length = wireBytes := by
  have consumed := specified.consumes
  unfold Span.length
  rw [specified.1, specified.2.1, consumed.position_eq]
  simp [wireBytes]

/-- The executable parser is equivalent to the independent full raw JoinSplit grammar. -/
theorem read_iff (cursor : Cursor) (view : View) (next : Cursor) :
    read cursor = .ok (view, next) ↔ ViewWireSpec cursor view next := by
  constructor
  · intro decoded
    by_cases available : wireBytes ≤ cursor.remaining
    · cases oldDecoded : readUInt64 cursor with
      | error error => simp [read, available, oldDecoded] at decoded
      | ok oldResult =>
        rcases oldResult with ⟨old, afterOld⟩
        cases newDecoded : readUInt64 afterOld with
        | error error => simp [read, available, oldDecoded, newDecoded] at decoded
        | ok newResult =>
          rcases newResult with ⟨new, afterNew⟩
          cases anchorDecoded : readHash32 afterNew with
          | error error => simp [read, available, oldDecoded, newDecoded, anchorDecoded] at decoded
          | ok anchorResult =>
            rcases anchorResult with ⟨anchor, afterAnchor⟩
            cases nullifier0Decoded : readHash32 afterAnchor with
            | error error => simp [read, available, oldDecoded, newDecoded, anchorDecoded,
              nullifier0Decoded] at decoded
            | ok nullifier0Result =>
              rcases nullifier0Result with ⟨nullifier0, afterNullifier0⟩
              cases nullifier1Decoded : readHash32 afterNullifier0 with
              | error error => simp [read, available, oldDecoded, newDecoded, anchorDecoded,
                nullifier0Decoded, nullifier1Decoded] at decoded
              | ok nullifier1Result =>
                rcases nullifier1Result with ⟨nullifier1, afterNullifier1⟩
                cases commitment0Decoded : readHash32 afterNullifier1 with
                | error error => simp [read, available, oldDecoded, newDecoded, anchorDecoded,
                  nullifier0Decoded, nullifier1Decoded, commitment0Decoded] at decoded
                | ok commitment0Result =>
                  rcases commitment0Result with ⟨commitment0, afterCommitment0⟩
                  cases commitment1Decoded : readHash32 afterCommitment0 with
                  | error error => simp [read, available, oldDecoded, newDecoded, anchorDecoded,
                    nullifier0Decoded, nullifier1Decoded, commitment0Decoded,
                    commitment1Decoded] at decoded
                  | ok commitment1Result =>
                    rcases commitment1Result with ⟨commitment1, afterCommitment1⟩
                    cases ephemeralDecoded : readHash32 afterCommitment1 with
                    | error error => simp [read, available, oldDecoded, newDecoded, anchorDecoded,
                      nullifier0Decoded, nullifier1Decoded, commitment0Decoded,
                      commitment1Decoded, ephemeralDecoded] at decoded
                    | ok ephemeralResult =>
                      rcases ephemeralResult with ⟨ephemeralKey, afterEphemeral⟩
                      cases randomDecoded : readHash32 afterEphemeral with
                      | error error => simp [read, available, oldDecoded, newDecoded, anchorDecoded,
                        nullifier0Decoded, nullifier1Decoded, commitment0Decoded,
                        commitment1Decoded, ephemeralDecoded, randomDecoded] at decoded
                      | ok randomResult =>
                        rcases randomResult with ⟨randomSeed, afterRandom⟩
                        cases mac0Decoded : readHash32 afterRandom with
                        | error error => simp [read, available, oldDecoded, newDecoded, anchorDecoded,
                          nullifier0Decoded, nullifier1Decoded, commitment0Decoded,
                          commitment1Decoded, ephemeralDecoded, randomDecoded, mac0Decoded] at decoded
                        | ok mac0Result =>
                          rcases mac0Result with ⟨mac0, afterMac0⟩
                          cases mac1Decoded : readHash32 afterMac0 with
                          | error error => simp [read, available, oldDecoded, newDecoded, anchorDecoded,
                            nullifier0Decoded, nullifier1Decoded, commitment0Decoded,
                            commitment1Decoded, ephemeralDecoded, randomDecoded, mac0Decoded,
                            mac1Decoded] at decoded
                          | ok mac1Result =>
                            rcases mac1Result with ⟨mac1, afterMac1⟩
                            cases proofDecoded : consume proofBytes afterMac1 with
                            | error error => simp [read, available, oldDecoded, newDecoded, anchorDecoded,
                              nullifier0Decoded, nullifier1Decoded, commitment0Decoded,
                              commitment1Decoded, ephemeralDecoded, randomDecoded, mac0Decoded,
                              mac1Decoded, proofDecoded] at decoded
                            | ok afterProof =>
                              cases ciphertext0Decoded : consume ciphertextBytes afterProof with
                              | error error => simp [read, available, oldDecoded, newDecoded, anchorDecoded,
                                nullifier0Decoded, nullifier1Decoded, commitment0Decoded,
                                commitment1Decoded, ephemeralDecoded, randomDecoded, mac0Decoded,
                                mac1Decoded, proofDecoded, ciphertext0Decoded] at decoded
                              | ok afterCiphertext0 =>
                                cases ciphertext1Decoded : consume ciphertextBytes afterCiphertext0 with
                                | error error => simp [read, available, oldDecoded, newDecoded, anchorDecoded,
                                  nullifier0Decoded, nullifier1Decoded, commitment0Decoded,
                                  commitment1Decoded, ephemeralDecoded, randomDecoded, mac0Decoded,
                                  mac1Decoded, proofDecoded, ciphertext0Decoded,
                                  ciphertext1Decoded] at decoded
                                | ok afterCiphertext1 =>
                                  let parsed : View :=
                                    { span := { start := cursor.position, stop := afterCiphertext1.position }
                                      vpubOld := old
                                      vpubNew := new
                                      anchor
                                      nullifiers := (nullifier0, nullifier1)
                                      commitments := (commitment0, commitment1)
                                      ephemeralKey
                                      randomSeed
                                      macs := (mac0, mac1) }
                                  have same : (parsed, afterCiphertext1) = (view, next) := by
                                    simpa [parsed, read, available, oldDecoded, newDecoded, anchorDecoded,
                                      nullifier0Decoded, nullifier1Decoded, commitment0Decoded,
                                      commitment1Decoded, ephemeralDecoded, randomDecoded, mac0Decoded,
                                      mac1Decoded, proofDecoded, ciphertext0Decoded,
                                      ciphertext1Decoded] using decoded
                                  obtain ⟨viewEq, nextEq⟩ := Prod.mk.inj same
                                  subst view
                                  subst next
                                  dsimp [parsed]
                                  obtain ⟨oldRaw, oldLE, oldEq⟩ :=
                                    (readUInt64_iff cursor old afterOld).mp oldDecoded
                                  obtain ⟨newRaw, newLE, newEq⟩ :=
                                    (readUInt64_iff afterOld new afterNew).mp newDecoded
                                  obtain ⟨anchorRaw, anchorLE, anchorEq⟩ :=
                                    (Zcash.Encoding.Words.readHash32_iff afterNew anchor afterAnchor).mp anchorDecoded
                                  obtain ⟨nullifier0Raw, nullifier0LE, nullifier0Eq⟩ :=
                                    (Zcash.Encoding.Words.readHash32_iff afterAnchor nullifier0 afterNullifier0).mp nullifier0Decoded
                                  obtain ⟨nullifier1Raw, nullifier1LE, nullifier1Eq⟩ :=
                                    (Zcash.Encoding.Words.readHash32_iff afterNullifier0 nullifier1 afterNullifier1).mp nullifier1Decoded
                                  obtain ⟨commitment0Raw, commitment0LE, commitment0Eq⟩ :=
                                    (Zcash.Encoding.Words.readHash32_iff afterNullifier1 commitment0 afterCommitment0).mp commitment0Decoded
                                  obtain ⟨commitment1Raw, commitment1LE, commitment1Eq⟩ :=
                                    (Zcash.Encoding.Words.readHash32_iff afterCommitment0 commitment1 afterCommitment1).mp commitment1Decoded
                                  obtain ⟨ephemeralRaw, ephemeralLE, ephemeralEq⟩ :=
                                    (Zcash.Encoding.Words.readHash32_iff afterCommitment1 ephemeralKey afterEphemeral).mp ephemeralDecoded
                                  obtain ⟨randomRaw, randomLE, randomEq⟩ :=
                                    (Zcash.Encoding.Words.readHash32_iff afterEphemeral randomSeed afterRandom).mp randomDecoded
                                  obtain ⟨mac0Raw, mac0LE, mac0Eq⟩ :=
                                    (Zcash.Encoding.Words.readHash32_iff afterRandom mac0 afterMac0).mp mac0Decoded
                                  obtain ⟨mac1Raw, mac1LE, mac1Eq⟩ :=
                                    (Zcash.Encoding.Words.readHash32_iff afterMac0 mac1 afterMac1).mp mac1Decoded
                                  have proofConsumes := (consume_iff proofBytes afterMac1 afterProof).mp proofDecoded
                                  have ciphertext0Consumes := (consume_iff ciphertextBytes afterProof afterCiphertext0).mp ciphertext0Decoded
                                  have ciphertext1Consumes := (consume_iff ciphertextBytes afterCiphertext0 afterCiphertext1).mp ciphertext1Decoded
                                  have oldPosition := oldLE.1.position_eq
                                  have newPosition := newLE.1.position_eq
                                  have anchorPosition := anchorLE.1.position_eq
                                  have nullifier0Position := nullifier0LE.1.position_eq
                                  have nullifier1Position := nullifier1LE.1.position_eq
                                  have commitment0Position := commitment0LE.1.position_eq
                                  have commitment1Position := commitment1LE.1.position_eq
                                  have ephemeralPosition := ephemeralLE.1.position_eq
                                  have randomPosition := randomLE.1.position_eq
                                  have mac0Position := mac0LE.1.position_eq
                                  have mac1Position := mac1LE.1.position_eq
                                  have proofPosition := proofConsumes.position_eq
                                  have ciphertext0Position := ciphertext0Consumes.position_eq
                                  have ciphertext1Position := ciphertext1Consumes.position_eq
                                  simp [proofBytes, ciphertextBytes] at proofPosition ciphertext0Position ciphertext1Position
                                  refine ⟨rfl, rfl, afterOld, afterNew, afterAnchor, afterNullifier0,
                                    afterNullifier1, afterCommitment0, afterCommitment1, afterEphemeral,
                                    afterRandom, afterMac0, afterMac1, afterProof, afterCiphertext0,
                                    ⟨oldRaw, oldLE, oldEq⟩, ⟨newRaw, newLE, newEq⟩,
                                    ⟨anchorRaw, anchorLE, anchorEq⟩,
                                    ⟨nullifier0Raw, nullifier0LE, nullifier0Eq⟩,
                                    ⟨nullifier1Raw, nullifier1LE, nullifier1Eq⟩,
                                    ⟨commitment0Raw, commitment0LE, commitment0Eq⟩,
                                    ⟨commitment1Raw, commitment1LE, commitment1Eq⟩,
                                    ⟨ephemeralRaw, ephemeralLE, ephemeralEq⟩,
                                    ⟨randomRaw, randomLE, randomEq⟩, ⟨mac0Raw, mac0LE, mac0Eq⟩,
                                    ⟨mac1Raw, mac1LE, mac1Eq⟩, ?_, ?_, ?_⟩
                                  · refine ⟨proofConsumes, ?_, ?_⟩
                                    · change cursor.position + 304 = afterMac1.position
                                      omega
                                    · change cursor.position + 600 = afterProof.position
                                      omega
                                  · refine ⟨ciphertext0Consumes, ?_, ?_⟩
                                    · change cursor.position + 600 = afterProof.position
                                      omega
                                    · change cursor.position + 1201 = afterCiphertext0.position
                                      omega
                                  · refine ⟨ciphertext1Consumes, ?_, ?_⟩
                                    · change cursor.position + 1201 = afterCiphertext0.position
                                      omega
                                    · change cursor.position + 1802 = afterCiphertext1.position
                                      omega
    · simp [read, available] at decoded
  · intro specified
    have consumed := specified.consumes
    have available : wireBytes ≤ cursor.remaining := by
      have fits := consumed.fits
      have endpoint := consumed.position_eq
      unfold Cursor.remaining
      omega
    rcases specified with ⟨spanStart, spanStop, afterOld, afterNew, afterAnchor,
      afterNullifier0, afterNullifier1, afterCommitment0, afterCommitment1,
      afterEphemeral, afterRandom, afterMac0, afterMac1, afterProof, afterCiphertext0,
      old, new, anchor, nullifier0, nullifier1, commitment0, commitment1, ephemeral,
      random, mac0, mac1, proof, ciphertext0, ciphertext1⟩
    rcases view with ⟨span, vpubOld, vpubNew, viewAnchor, viewNullifiers, viewCommitments,
      viewEphemeral, viewRandom, viewMacs⟩
    rcases span with ⟨spanStart', spanStop'⟩
    change spanStart' = cursor.position at spanStart
    change spanStop' = next.position at spanStop
    subst spanStart'
    subst spanStop'
    have oldDecoded := (readUInt64_iff cursor vpubOld afterOld).mpr old
    have newDecoded := (readUInt64_iff afterOld vpubNew afterNew).mpr new
    have anchorDecoded := (Zcash.Encoding.Words.readHash32_iff afterNew viewAnchor afterAnchor).mpr anchor
    have nullifier0Decoded := (Zcash.Encoding.Words.readHash32_iff afterAnchor viewNullifiers.1 afterNullifier0).mpr nullifier0
    have nullifier1Decoded := (Zcash.Encoding.Words.readHash32_iff afterNullifier0 viewNullifiers.2 afterNullifier1).mpr nullifier1
    have commitment0Decoded := (Zcash.Encoding.Words.readHash32_iff afterNullifier1 viewCommitments.1 afterCommitment0).mpr commitment0
    have commitment1Decoded := (Zcash.Encoding.Words.readHash32_iff afterCommitment0 viewCommitments.2 afterCommitment1).mpr commitment1
    have ephemeralDecoded := (Zcash.Encoding.Words.readHash32_iff afterCommitment1 viewEphemeral afterEphemeral).mpr ephemeral
    have randomDecoded := (Zcash.Encoding.Words.readHash32_iff afterEphemeral viewRandom afterRandom).mpr random
    have mac0Decoded := (Zcash.Encoding.Words.readHash32_iff afterRandom viewMacs.1 afterMac0).mpr mac0
    have mac1Decoded := (Zcash.Encoding.Words.readHash32_iff afterMac0 viewMacs.2 afterMac1).mpr mac1
    have proofDecoded := (consume_iff proofBytes afterMac1 afterProof).mpr proof.1
    have ciphertext0Decoded := (consume_iff ciphertextBytes afterProof afterCiphertext0).mpr ciphertext0.1
    have ciphertext1Decoded := (consume_iff ciphertextBytes afterCiphertext0 next).mpr ciphertext1.1
    simp [read, available, oldDecoded, newDecoded, anchorDecoded, nullifier0Decoded,
      nullifier1Decoded, commitment0Decoded, commitment1Decoded, ephemeralDecoded,
      randomDecoded, mac0Decoded, mac1Decoded, proofDecoded, ciphertext0Decoded,
      ciphertext1Decoded]

/-- Exact framing accepts precisely a full bounded JoinSplit view. -/
theorem readExact_iff (cursor : Cursor) (view : View) :
    readExact cursor = .ok view ↔ ViewWireSpec cursor view { cursor with position := cursor.limit } := by
  constructor
  · intro decoded
    cases readResult : read cursor with
    | error error => simp [readExact, readResult] at decoded
    | ok parsed =>
      rcases parsed with ⟨parsedView, next⟩
      by_cases exact : next.position = cursor.limit
      · have viewEq : parsedView = view := by simpa [readExact, readResult, exact] using decoded
        subst view
        have parsedSpec := (read_iff cursor parsedView next).mp readResult
        have final : next = { cursor with position := cursor.limit } := by
          have c := parsedSpec.consumes
          cases cursor
          cases next
          simp_all [Cursor.Consumes, Cursor.advance]
        rw [← final]
        exact parsedSpec
      · simp [readExact, readResult, exact] at decoded
  · intro specified
    have parsed := (read_iff cursor view { cursor with position := cursor.limit }).mpr specified
    simp [readExact, parsed]

/-- A source amount that satisfies a money bound below the sign-bit boundary
has the same signed native interpretation. -/
theorem sourceAmount_eq_nativeCAmount_of_monetary (maxMoney : Int) (word : UInt64)
    (maximumBelowSign : maxMoney < 9_223_372_036_854_775_808)
    (money : sourceMonetary maxMoney word = true) :
    sourceAmount word = nativeCAmount word := by
  have sourceBound : sourceAmount word ≤ maxMoney := by
    simpa [sourceMonetary] using money
  have wordBelowSign : word.toNat < 9_223_372_036_854_775_808 := by
    have wordBelowSignInt : (word.toNat : Int) < 9_223_372_036_854_775_808 := by
      rw [sourceAmount, Zcash.Pools.Sprout.Fields.sourceAmount] at sourceBound
      exact Int.lt_of_le_of_lt sourceBound maximumBelowSign
    change Int.ofNat word.toNat < Int.ofNat 9_223_372_036_854_775_808 at wordBelowSignInt
    exact Int.ofNat_lt.mp wordBelowSignInt
  unfold sourceAmount nativeCAmount Zcash.Pools.Sprout.Fields.sourceAmount
    Zcash.Pools.Sprout.Fields.nativeCAmount signedI64FromWord
  simp [wordBelowSign]

/-- With a monetary maximum below the sign bit, source and native checks have
the same result for every raw uint64 word, including both out-of-range cases. -/
theorem sourceMonetary_eq_nativeMonetary (maxMoney : Int)
    (maximumBelowSign : maxMoney < 9_223_372_036_854_775_808) (word : UInt64) :
    sourceMonetary maxMoney word = nativeMonetary maxMoney word := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro source
    by_cases below : word.toNat < 9_223_372_036_854_775_808
    · have same : sourceAmount word = nativeCAmount word := by
        unfold sourceAmount nativeCAmount Zcash.Pools.Sprout.Fields.sourceAmount
          Zcash.Pools.Sprout.Fields.nativeCAmount signedI64FromWord
        simp [below]
      unfold nativeMonetary
      rw [← same]
      simpa [sourceMonetary, sourceAmount, Zcash.Pools.Sprout.Fields.sourceAmount] using source
    · have wordHigh : (9_223_372_036_854_775_808 : Int) ≤ Int.ofNat word.toNat := by
        change Int.ofNat 9_223_372_036_854_775_808 ≤ Int.ofNat word.toNat
        exact Int.ofNat_le.mpr (Nat.le_of_not_gt below)
      exfalso
      unfold sourceMonetary at source
      have sourceBound : sourceAmount word ≤ maxMoney := of_decide_eq_true source
      unfold sourceAmount Zcash.Pools.Sprout.Fields.sourceAmount at sourceBound
      omega
  · intro native
    by_cases below : word.toNat < 9_223_372_036_854_775_808
    · have same : sourceAmount word = nativeCAmount word := by
        unfold sourceAmount nativeCAmount Zcash.Pools.Sprout.Fields.sourceAmount
          Zcash.Pools.Sprout.Fields.nativeCAmount signedI64FromWord
        simp [below]
      unfold sourceMonetary
      rw [same]
      unfold nativeMonetary at native
      exact (Bool.and_eq_true_iff.mp native).2
    · have wordBound : word.toNat < 18_446_744_073_709_551_616 := by
        simpa only [UInt64.size] using word.toNat_lt_size
      have nativeNegative : nativeCAmount word < 0 := by
        unfold nativeCAmount Zcash.Pools.Sprout.Fields.nativeCAmount signedI64FromWord
        simp [below]
        have wordBoundInt : Int.ofNat word.toNat < 18_446_744_073_709_551_616 := by
          change Int.ofNat word.toNat < Int.ofNat 18_446_744_073_709_551_616
          exact Int.ofNat_lt.mpr wordBound
        omega
      exfalso
      unfold nativeMonetary at native
      have nativeNonnegative : 0 ≤ nativeCAmount word :=
        of_decide_eq_true (Bool.and_eq_true_iff.mp native).1
      omega

/-- Under source monetary bounds, both projections construct the same retained
JoinSplit fields from their common raw view. -/
theorem sourceFields_eq_nativeFields_of_monetary (maxMoney : Int)
    (maximumBelowSign : maxMoney < 9_223_372_036_854_775_808) (view : View)
    (oldMoney : sourceMonetary maxMoney view.vpubOld = true)
    (newMoney : sourceMonetary maxMoney view.vpubNew = true) :
    sourceFields view = nativeFields view := by
  unfold sourceFields nativeFields
  rw [sourceAmount_eq_nativeCAmount_of_monetary maxMoney view.vpubOld maximumBelowSign oldMoney,
    sourceAmount_eq_nativeCAmount_of_monetary maxMoney view.vpubNew maximumBelowSign newMoney]

/-- On every raw word and a natural money limit below the sign bit, native
nonnegative range checking is exactly the unsigned source range. -/
theorem nativeCAmount_in_range_iff (maxMoney : Nat)
    (belowSign : maxMoney < 9_223_372_036_854_775_808) (word : UInt64) :
    (0 ≤ nativeCAmount word ∧ nativeCAmount word ≤ Int.ofNat maxMoney) ↔ word.toNat ≤ maxMoney := by
  have same := sourceMonetary_eq_nativeMonetary (Int.ofNat maxMoney) (Int.ofNat_lt.2 belowSign) word
  have meaning : nativeMonetary (Int.ofNat maxMoney) word = true ↔
      (0 ≤ nativeCAmount word ∧ nativeCAmount word ≤ Int.ofNat maxMoney) := by
    simp [nativeMonetary]
  rw [← meaning, ← same]
  exact decide_eq_true_iff.trans Int.ofNat_le

/-- The source and native JoinSplit monetary predicates agree on all unsigned
wire pairs, including the at-least-one-zero condition. This is not equality
of raw projections outside the successful monetary domain. -/
theorem validJoinSplit_eq_nativeValidJoinSplit (maxMoney : Int)
    (belowSign : maxMoney < 9_223_372_036_854_775_808) (view : View) :
    Zcash.Pools.Sprout.validJoinSplit maxMoney (sourceFields view) =
      nativeValidJoinSplit maxMoney view := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro accepted
    have check := Bool.and_eq_true_iff.1
      ((Bool.and_eq_true_iff.1 accepted).1)
    have old : sourceMonetary maxMoney view.vpubOld = true := (Bool.and_eq_true_iff.1 check.1).2
    have new : sourceMonetary maxMoney view.vpubNew = true := (Bool.and_eq_true_iff.1 check.2).2
    simpa only [nativeValidJoinSplit,
      ← sourceFields_eq_nativeFields_of_monetary maxMoney belowSign view old new] using accepted
  · intro accepted
    have check := Bool.and_eq_true_iff.1
      ((Bool.and_eq_true_iff.1 accepted).1)
    have old : nativeMonetary maxMoney view.vpubOld = true := check.1
    have new : nativeMonetary maxMoney view.vpubNew = true := check.2
    have same := sourceFields_eq_nativeFields_of_monetary maxMoney belowSign view
      ((sourceMonetary_eq_nativeMonetary maxMoney belowSign _).trans old)
      ((sourceMonetary_eq_nativeMonetary maxMoney belowSign _).trans new)
    simpa only [nativeValidJoinSplit, same] using accepted

/-- A raw JoinSplit's end is its start plus its fixed width. -/
theorem ViewWireSpec.advances {cursor : Cursor} {view : View} {next : Cursor}
    (specified : ViewWireSpec cursor view next) : cursor.AdvancesAtLeast next wireBytes :=
  elementMinimum specified

/-- Exact framing rejects a decoded proper prefix with remaining trailing bytes. -/
theorem readExact_rejects_trailing (cursor : Cursor) (view : View) (next : Cursor)
    (parsed : read cursor = .ok (view, next)) (trailing : next.position ≠ cursor.limit) :
    readExact cursor = .error .trailingBytes := by
  simp [readExact, parsed, trailing]
  rfl

/-- All derived opaque ranges are ordered and bounded in the original source. -/
theorem ViewWireSpec.opaqueSpansValid {cursor : Cursor} {view : View} {next : Cursor}
    (specified : ViewWireSpec cursor view next) :
    view.proofSpan.ValidFor cursor.bytes ∧
      view.firstCiphertextSpan.ValidFor cursor.bytes ∧
        view.secondCiphertextSpan.ValidFor cursor.bytes := by
  have consumed := specified.consumes
  have offsets := specified.fixedOffsets
  have sourceBound := consumed.2.2
  have sourceBytes := consumed.1.2
  have endpoint := consumed.position_eq
  simp [wireBytes] at endpoint
  constructor
  · constructor
    · rw [offsets.1, offsets.2.1]
      omega
    · rw [offsets.2.1]
      omega
  constructor
  · constructor
    · rw [offsets.2.2.1, offsets.2.2.2.1]
      omega
    · rw [offsets.2.2.2.1]
      omega
  · constructor
    · rw [offsets.2.2.2.2.1, offsets.2.2.2.2.2]
      omega
    · rw [offsets.2.2.2.2.2]
      exact Nat.le_trans sourceBound sourceBytes

/-- Materializing a specified source view produces correctly sized opaque
material for the raw value encoder. -/
theorem ViewWireSpec.materialize_wellFormed {cursor : Cursor} {view : View} {next : Cursor}
    (specified : ViewWireSpec cursor view next) :
    (View.materialize cursor.bytes view).WellFormed := by
  have valid := specified.opaqueSpansValid
  have offsets := specified.fixedOffsets
  have endpoint := specified.consumes.position_eq
  simp [wireBytes] at endpoint
  unfold Value.WellFormed View.materialize
  constructor
  · rw [Span.extract_size valid.1]
    unfold Span.length
    rw [offsets.1, offsets.2.1]
    simp [proofBytes]
  constructor
  · rw [Span.extract_size valid.2.1]
    unfold Span.length
    rw [offsets.2.2.1, offsets.2.2.2.1]
    simp [ciphertextBytes]
  · rw [Span.extract_size valid.2.2]
    unfold Span.length
    rw [offsets.2.2.2.2.1, offsets.2.2.2.2.2]
    simp [ciphertextBytes]
    omega
/-- Transport the complete raw JoinSplit grammar to equal consumed bytes at the
same coordinates. The view is retained unchanged because it owns no cursor or
backing array. -/
theorem ViewWireSpec.replace_source {cursor next replacement : Cursor} {view : View}
    (source : ViewWireSpec cursor view next) (frame : cursor.Replacement next replacement) :
    ViewWireSpec replacement view { replacement with position := next.position } := by
  rcases source with ⟨spanStart, spanStop, afterOld, afterNew, afterAnchor,
    afterNullifier0, afterNullifier1, afterCommitment0, afterCommitment1,
    afterEphemeral, afterRandom, afterMac0, afterMac1, afterProof, afterCiphertext0,
    old, new, anchor, nullifier0, nullifier1, commitment0, commitment1, ephemeral,
    random, mac0, mac1, proof, ciphertext0, ciphertext1⟩
  rcases old with ⟨oldRaw, oldLE, oldEq⟩
  rcases new with ⟨newRaw, newLE, newEq⟩
  rcases anchor with ⟨anchorRaw, anchorLE, anchorEq⟩
  rcases nullifier0 with ⟨nullifier0Raw, nullifier0LE, nullifier0Eq⟩
  rcases nullifier1 with ⟨nullifier1Raw, nullifier1LE, nullifier1Eq⟩
  rcases commitment0 with ⟨commitment0Raw, commitment0LE, commitment0Eq⟩
  rcases commitment1 with ⟨commitment1Raw, commitment1LE, commitment1Eq⟩
  rcases ephemeral with ⟨ephemeralRaw, ephemeralLE, ephemeralEq⟩
  rcases random with ⟨randomRaw, randomLE, randomEq⟩
  rcases mac0 with ⟨mac0Raw, mac0LE, mac0Eq⟩
  rcases mac1 with ⟨mac1Raw, mac1LE, mac1Eq⟩
  have throughNew := Cursor.Consumes.trans oldLE.1 newLE.1
  have throughAnchor := Cursor.Consumes.trans throughNew anchorLE.1
  have throughNullifier0 := Cursor.Consumes.trans throughAnchor nullifier0LE.1
  have throughNullifier1 := Cursor.Consumes.trans throughNullifier0 nullifier1LE.1
  have throughCommitment0 := Cursor.Consumes.trans throughNullifier1 commitment0LE.1
  have throughCommitment1 := Cursor.Consumes.trans throughCommitment0 commitment1LE.1
  have throughEphemeral := Cursor.Consumes.trans throughCommitment1 ephemeralLE.1
  have throughRandom := Cursor.Consumes.trans throughEphemeral randomLE.1
  have throughMac0 := Cursor.Consumes.trans throughRandom mac0LE.1
  have throughMac1 := Cursor.Consumes.trans throughMac0 mac1LE.1
  have throughProof := Cursor.Consumes.trans throughMac1 proof.1
  have throughCiphertext0 := Cursor.Consumes.trans throughProof ciphertext0.1
  have all := Cursor.Consumes.trans throughCiphertext0 ciphertext1.1
  have oldPosition := oldLE.1.position_eq
  have newPosition := newLE.1.position_eq
  have anchorPosition := anchorLE.1.position_eq
  have nullifier0Position := nullifier0LE.1.position_eq
  have nullifier1Position := nullifier1LE.1.position_eq
  have commitment0Position := commitment0LE.1.position_eq
  have commitment1Position := commitment1LE.1.position_eq
  have ephemeralPosition := ephemeralLE.1.position_eq
  have randomPosition := randomLE.1.position_eq
  have mac0Position := mac0LE.1.position_eq
  have mac1Position := mac1LE.1.position_eq
  have proofPosition := proof.1.position_eq
  have ciphertext0Position := ciphertext0.1.position_eq
  have ciphertext1Position := ciphertext1.1.position_eq
  obtain ⟨oldFrame, tail⟩ := frame.split oldLE.1.advances (by omega)
  obtain ⟨newFrame, tail⟩ := tail.split newLE.1.advances (by omega)
  obtain ⟨anchorFrame, tail⟩ := tail.split anchorLE.1.advances (by omega)
  obtain ⟨nullifier0Frame, tail⟩ := tail.split nullifier0LE.1.advances (by omega)
  obtain ⟨nullifier1Frame, tail⟩ := tail.split nullifier1LE.1.advances (by omega)
  obtain ⟨commitment0Frame, tail⟩ := tail.split commitment0LE.1.advances (by omega)
  obtain ⟨commitment1Frame, tail⟩ := tail.split commitment1LE.1.advances (by omega)
  obtain ⟨ephemeralFrame, tail⟩ := tail.split ephemeralLE.1.advances (by omega)
  obtain ⟨randomFrame, tail⟩ := tail.split randomLE.1.advances (by omega)
  obtain ⟨mac0Frame, tail⟩ := tail.split mac0LE.1.advances (by omega)
  obtain ⟨mac1Frame, tail⟩ := tail.split mac1LE.1.advances (by omega)
  obtain ⟨proofFrame, tail⟩ := tail.split proof.1.advances (by omega)
  obtain ⟨ciphertext0Frame, ciphertext1Frame⟩ :=
    tail.split ciphertext0.1.advances (by omega)
  exact ⟨spanStart.trans frame.start_eq.symm, spanStop, _, _, _, _, _, _, _, _, _, _, _,
    _, _, ⟨oldRaw, oldLE.replace_source oldFrame, oldEq⟩,
    ⟨newRaw, newLE.replace_source newFrame, newEq⟩,
    ⟨anchorRaw, anchorLE.replace_source anchorFrame, anchorEq⟩,
    ⟨nullifier0Raw, nullifier0LE.replace_source nullifier0Frame, nullifier0Eq⟩,
    ⟨nullifier1Raw, nullifier1LE.replace_source nullifier1Frame, nullifier1Eq⟩,
    ⟨commitment0Raw, commitment0LE.replace_source commitment0Frame, commitment0Eq⟩,
    ⟨commitment1Raw, commitment1LE.replace_source commitment1Frame, commitment1Eq⟩,
    ⟨ephemeralRaw, ephemeralLE.replace_source ephemeralFrame, ephemeralEq⟩,
    ⟨randomRaw, randomLE.replace_source randomFrame, randomEq⟩,
    ⟨mac0Raw, mac0LE.replace_source mac0Frame, mac0Eq⟩,
    ⟨mac1Raw, mac1LE.replace_source mac1Frame, mac1Eq⟩,
    proof.replace_source proofFrame, ciphertext0.replace_source ciphertext0Frame,
    ciphertext1.replace_source ciphertext1Frame⟩

/-- Replacing an equal raw source interval preserves every materialized opaque
proof and ciphertext byte, while retaining the identical view. -/
theorem ViewWireSpec.materialize_replace_source
    {cursor next replacement : Cursor} {view : View}
    (source : ViewWireSpec cursor view next) (frame : cursor.Replacement next replacement) :
    View.materialize replacement.bytes view = View.materialize cursor.bytes view := by
  have valid := source.opaqueSpansValid
  have offsets := source.fixedOffsets
  have consumed := source.consumes
  have endpoint := consumed.position_eq
  simp [wireBytes] at endpoint
  have sameExtract (span : Span) (spanValid : span.ValidFor cursor.bytes)
      (within : span.Within { start := cursor.position, stop := next.position }) :
      span.extract replacement.bytes = span.extract cursor.bytes := by
    have replacementValid : span.ValidFor replacement.bytes :=
      ⟨spanValid.1, Nat.le_trans within.2 (Nat.le_trans frame.fits frame.valid.2)⟩
    have agrees : span.Agrees cursor.bytes replacement.bytes :=
      frame.agrees.subspan within
    exact ((Span.agrees_iff_extract_eq spanValid replacementValid).mp agrees).symm
  have proofExtract := sameExtract view.proofSpan valid.1 (by
    change cursor.position ≤ view.proofSpan.start ∧ view.proofSpan.stop ≤ next.position
    rw [offsets.1, offsets.2.1]
    constructor <;> omega)
  have ciphertext0Extract := sameExtract view.firstCiphertextSpan valid.2.1 (by
    change cursor.position ≤ view.firstCiphertextSpan.start ∧
      view.firstCiphertextSpan.stop ≤ next.position
    rw [offsets.2.2.1, offsets.2.2.2.1]
    constructor <;> omega)
  have ciphertext1Extract := sameExtract view.secondCiphertextSpan valid.2.2 (by
    change cursor.position ≤ view.secondCiphertextSpan.start ∧
      view.secondCiphertextSpan.stop ≤ next.position
    rw [offsets.2.2.2.2.1, offsets.2.2.2.2.2]
    constructor <;> omega)
  simp [View.materialize, proofExtract, ciphertext0Extract, ciphertext1Extract]

/-- Prefix parsing depends only on its consumed raw interval; the zero-copy view
is unchanged under source replacement. -/
theorem read_locality {cursor next replacement : Cursor} {view : View}
    (decoded : read cursor = .ok (view, next)) (frame : cursor.Replacement next replacement) :
    read replacement = .ok (view, { replacement with position := next.position }) ∧
      View.materialize replacement.bytes view = View.materialize cursor.bytes view := by
  have source := (read_iff cursor view next).mp decoded
  exact ⟨(read_iff replacement view _).mpr (source.replace_source frame),
    source.materialize_replace_source frame⟩

/-- Cutting a replacement view at the consumed endpoint yields exact framing
without changing the caller-materialized JoinSplit value. -/
theorem readExact_restrict_to_prefix {cursor next replacement : Cursor} {view : View}
    (decoded : read cursor = .ok (view, next)) (frame : cursor.Replacement next replacement) :
    let exactCursor := { replacement with limit := next.position }
    readExact exactCursor = .ok view ∧
      View.materialize exactCursor.bytes view = View.materialize cursor.bytes view := by
  let exactCursor := { replacement with limit := next.position }
  have source := (read_iff cursor view next).mp decoded
  have consumed := source.consumes
  have exactFrame : cursor.Replacement next exactCursor := by
    refine ⟨?_, frame.start_eq, Nat.le_refl _, frame.agrees⟩
    constructor
    · change replacement.position ≤ next.position
      rw [frame.start_eq]
      have endpoint := consumed.position_eq
      simp [wireBytes] at endpoint
      omega
    · exact Nat.le_trans frame.fits frame.valid.2
  exact ⟨(readExact_iff exactCursor view).mpr (source.replace_source exactFrame),
    source.materialize_replace_source exactFrame⟩

/-- Proper suffix bytes remain outside the parsed raw JoinSplit prefix and are
rejected by exact framing. -/
theorem read_locality_with_trailing {cursor next replacement : Cursor} {view : View}
    (decoded : read cursor = .ok (view, next)) (frame : cursor.Replacement next replacement)
    (trailing : next.position < replacement.limit) :
    read replacement = .ok (view, { replacement with position := next.position }) ∧
      View.materialize replacement.bytes view = View.materialize cursor.bytes view ∧
        readExact replacement = .error .trailingBytes := by
  obtain ⟨sameRead, sameValue⟩ := read_locality decoded frame
  exact ⟨sameRead, sameValue,
    readExact_rejects_trailing replacement view _ sameRead (Nat.ne_of_lt trailing)⟩
/-- The executable BCTV14 lead-byte test is exactly its independent span-local
prefix-shape predicate. -/
theorem bctv14PrefixShape_iff (bytes : ByteArray) (proof : Span) :
    bctv14PrefixShape bytes proof = true ↔ BCTV14PrefixShape bytes proof := by
  simp [bctv14PrefixShape, hasBCTV14G1Lead, hasBCTV14G2Lead,
    BCTV14PrefixShape, Span.ValidFor, and_assoc]
end Zcash.Pools.Sprout.Wire
