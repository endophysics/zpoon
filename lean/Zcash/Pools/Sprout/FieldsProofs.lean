module

public import Zcash.Encoding.Fields.ReconstructionProofs
public import Zcash.Encoding.Words.Proofs
public import Zcash.Pools.Sprout.FieldsExec

@[expose] public section

namespace Zcash.Pools.Sprout.Fields

open Zcash.Encoding.Fields
open Zcash.Encoding.Words
open Zcash.Types

attribute [local simp] bind pure Functor.map Except.bind Except.map Except.pure

theorem readUInt64_iff (cursor : Cursor) (value : UInt64) (next : Cursor) :
    readUInt64 cursor = .ok (value, next) ↔ UInt64WireSpec cursor value next := by
  constructor
  · intro decoded
    cases field : readLE 8 cursor with
    | error error => simp [readUInt64, field] at decoded
    | ok result =>
      rcases result with ⟨raw, after⟩
      have same : (UInt64.ofNat raw, after) = (value, next) := by
        simpa [readUInt64, field] using decoded
      obtain ⟨valueEq, nextEq⟩ := Prod.mk.inj same
      subst value
      subst next
      exact ⟨raw, (readLE_iff 8 cursor raw after).mp field, rfl⟩
  · rintro ⟨raw, specified, valueEq⟩
    subst value
    simp [readUInt64, (readLE_iff 8 cursor raw next).mpr specified]

theorem UInt64WireSpec.raw_eq_toNat {cursor : Cursor} {value : UInt64} {next : Cursor}
    (specified : UInt64WireSpec cursor value next) :
    ∃ raw, LESpec 8 cursor raw next ∧ value.toNat = raw := by
  rcases specified with ⟨raw, rawSpec, valueEq⟩
  subst value
  refine ⟨raw, rawSpec, ?_⟩
  apply UInt64.toNat_ofNat_of_lt
  exact LESpec_value_range rawSpec

theorem UInt64WireSpec.source_extract {cursor : Cursor} {value : UInt64} {next : Cursor}
    (specified : UInt64WireSpec cursor value next) :
    cursor.bytes.extract cursor.position next.position = appendUInt64 ByteArray.empty value := by
  rcases specified.raw_eq_toNat with ⟨raw, rawSpec, rawEq⟩
  change cursor.bytes.extract cursor.position next.position = appendLE ByteArray.empty 8 value.toNat
  rw [rawEq]
  exact appendLE_extract_of_spec rawSpec

theorem ScalarWireSpec.consumes {cursor : Cursor} {value : Scalars} {next : Cursor}
    (specified : ScalarWireSpec cursor value next) : cursor.Consumes next scalarBytes := by
  rcases specified with ⟨afterOld, afterNew, afterAnchor, afterNullifier0, afterNullifier1,
    afterCommitment0, afterCommitment1, afterEphemeral, afterRandom, afterMac0,
    old, new, anchor, nullifier0, nullifier1, commitment0, commitment1, ephemeral,
    random, mac0, mac1⟩
  rcases old with ⟨_, old, _⟩
  rcases new with ⟨_, new, _⟩
  rcases anchor with ⟨_, anchor, _⟩
  rcases nullifier0 with ⟨_, nullifier0, _⟩
  rcases nullifier1 with ⟨_, nullifier1, _⟩
  rcases commitment0 with ⟨_, commitment0, _⟩
  rcases commitment1 with ⟨_, commitment1, _⟩
  rcases ephemeral with ⟨_, ephemeral, _⟩
  rcases random with ⟨_, random, _⟩
  rcases mac0 with ⟨_, mac0, _⟩
  rcases mac1 with ⟨_, mac1, _⟩
  have all := Cursor.Consumes.trans
    (Cursor.Consumes.trans
      (Cursor.Consumes.trans
        (Cursor.Consumes.trans
          (Cursor.Consumes.trans
            (Cursor.Consumes.trans
              (Cursor.Consumes.trans
                (Cursor.Consumes.trans
                  (Cursor.Consumes.trans
                    (Cursor.Consumes.trans old.1 new.1) anchor.1)
                    nullifier0.1) nullifier1.1) commitment0.1) commitment1.1)
            ephemeral.1) random.1) mac0.1) mac1.1
  simpa [scalarBytes] using all

theorem ScalarWireSpec.fixedOffsets {cursor : Cursor} {value : Scalars} {next : Cursor}
    (specified : ScalarWireSpec cursor value next) : next.position = cursor.position + scalarBytes := by
  exact specified.consumes.position_eq

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem read_iff (cursor : Cursor) (value : Scalars) (next : Cursor) :
    read cursor = .ok (value, next) ↔ ScalarWireSpec cursor value next := by
  constructor
  · intro decoded
    cases oldDecoded : readUInt64 cursor with
    | error error => simp [read, oldDecoded] at decoded
    | ok oldResult =>
      rcases oldResult with ⟨old, afterOld⟩
      cases newDecoded : readUInt64 afterOld with
      | error error => simp [read, oldDecoded, newDecoded] at decoded
      | ok newResult =>
        rcases newResult with ⟨new, afterNew⟩
        cases anchorDecoded : readHash32 afterNew with
        | error error => simp [read, oldDecoded, newDecoded, anchorDecoded] at decoded
        | ok anchorResult =>
          rcases anchorResult with ⟨anchor, afterAnchor⟩
          cases n0Decoded : readHash32 afterAnchor with
          | error error => simp [read, oldDecoded, newDecoded, anchorDecoded, n0Decoded] at decoded
          | ok n0Result =>
            rcases n0Result with ⟨n0, afterN0⟩
            cases n1Decoded : readHash32 afterN0 with
            | error error => simp [read, oldDecoded, newDecoded, anchorDecoded, n0Decoded, n1Decoded] at decoded
            | ok n1Result =>
              rcases n1Result with ⟨n1, afterN1⟩
              cases c0Decoded : readHash32 afterN1 with
              | error error => simp [read, oldDecoded, newDecoded, anchorDecoded, n0Decoded, n1Decoded, c0Decoded] at decoded
              | ok c0Result =>
                rcases c0Result with ⟨c0, afterC0⟩
                cases c1Decoded : readHash32 afterC0 with
                | error error => simp [read, oldDecoded, newDecoded, anchorDecoded, n0Decoded, n1Decoded, c0Decoded, c1Decoded] at decoded
                | ok c1Result =>
                  rcases c1Result with ⟨c1, afterC1⟩
                  cases epkDecoded : readHash32 afterC1 with
                  | error error => simp [read, oldDecoded, newDecoded, anchorDecoded, n0Decoded, n1Decoded, c0Decoded, c1Decoded, epkDecoded] at decoded
                  | ok epkResult =>
                    rcases epkResult with ⟨epk, afterEpk⟩
                    cases seedDecoded : readHash32 afterEpk with
                    | error error => simp [read, oldDecoded, newDecoded, anchorDecoded, n0Decoded, n1Decoded, c0Decoded, c1Decoded, epkDecoded, seedDecoded] at decoded
                    | ok seedResult =>
                      rcases seedResult with ⟨seed, afterSeed⟩
                      cases mac0Decoded : readHash32 afterSeed with
                      | error error => simp [read, oldDecoded, newDecoded, anchorDecoded, n0Decoded, n1Decoded, c0Decoded, c1Decoded, epkDecoded, seedDecoded, mac0Decoded] at decoded
                      | ok mac0Result =>
                        rcases mac0Result with ⟨mac0, afterMac0⟩
                        cases mac1Decoded : readHash32 afterMac0 with
                        | error error => simp [read, oldDecoded, newDecoded, anchorDecoded, n0Decoded, n1Decoded, c0Decoded, c1Decoded, epkDecoded, seedDecoded, mac0Decoded, mac1Decoded] at decoded
                        | ok mac1Result =>
                          rcases mac1Result with ⟨mac1, afterMac1⟩
                          let parsed : Scalars := Scalars.mk old new anchor (n0, n1) (c0, c1)
                            epk seed (mac0, mac1)
                          have same : (parsed, afterMac1) = (value, next) := by
                            simpa [read, parsed, oldDecoded, newDecoded, anchorDecoded, n0Decoded,
                              n1Decoded, c0Decoded, c1Decoded, epkDecoded, seedDecoded, mac0Decoded,
                              mac1Decoded] using decoded
                          obtain ⟨valueEq, nextEq⟩ := Prod.mk.inj same
                          subst value
                          subst next
                          exact ⟨afterOld, afterNew, afterAnchor, afterN0, afterN1, afterC0,
                            afterC1, afterEpk, afterSeed, afterMac0,
                            (readUInt64_iff _ _ _).mp oldDecoded,
                            (readUInt64_iff _ _ _).mp newDecoded,
                            (Zcash.Encoding.Words.readHash32_iff _ _ _).mp anchorDecoded,
                            (Zcash.Encoding.Words.readHash32_iff _ _ _).mp n0Decoded,
                            (Zcash.Encoding.Words.readHash32_iff _ _ _).mp n1Decoded,
                            (Zcash.Encoding.Words.readHash32_iff _ _ _).mp c0Decoded,
                            (Zcash.Encoding.Words.readHash32_iff _ _ _).mp c1Decoded,
                            (Zcash.Encoding.Words.readHash32_iff _ _ _).mp epkDecoded,
                            (Zcash.Encoding.Words.readHash32_iff _ _ _).mp seedDecoded,
                            (Zcash.Encoding.Words.readHash32_iff _ _ _).mp mac0Decoded,
                            (Zcash.Encoding.Words.readHash32_iff _ _ _).mp mac1Decoded⟩
  · rintro ⟨afterOld, afterNew, afterAnchor, afterN0, afterN1, afterC0, afterC1, afterEpk,
      afterSeed, afterMac0, old, new, anchor, n0, n1, c0, c1, epk, seed, mac0, mac1⟩
    have oldDecoded := (readUInt64_iff _ _ _).mpr old
    have newDecoded := (readUInt64_iff _ _ _).mpr new
    have anchorDecoded := (Zcash.Encoding.Words.readHash32_iff _ _ _).mpr anchor
    have n0Decoded := (Zcash.Encoding.Words.readHash32_iff _ _ _).mpr n0
    have n1Decoded := (Zcash.Encoding.Words.readHash32_iff _ _ _).mpr n1
    have c0Decoded := (Zcash.Encoding.Words.readHash32_iff _ _ _).mpr c0
    have c1Decoded := (Zcash.Encoding.Words.readHash32_iff _ _ _).mpr c1
    have epkDecoded := (Zcash.Encoding.Words.readHash32_iff _ _ _).mpr epk
    have seedDecoded := (Zcash.Encoding.Words.readHash32_iff _ _ _).mpr seed
    have mac0Decoded := (Zcash.Encoding.Words.readHash32_iff _ _ _).mpr mac0
    have mac1Decoded := (Zcash.Encoding.Words.readHash32_iff _ _ _).mpr mac1
    simp [read, oldDecoded, newDecoded, anchorDecoded, n0Decoded, n1Decoded, c0Decoded,
      c1Decoded, epkDecoded, seedDecoded, mac0Decoded, mac1Decoded]

theorem sourceAmount_eq_nativeCAmount_of_monetary (maxMoney : Int) (word : UInt64)
    (maximumBelowSign : maxMoney < 9_223_372_036_854_775_808)
    (money : sourceMonetary maxMoney word = true) :
    sourceAmount word = nativeCAmount word := by
  have sourceBound : sourceAmount word ≤ maxMoney := by simpa [sourceMonetary] using money
  have wordBelowSign : word.toNat < 9_223_372_036_854_775_808 := by
    have : (word.toNat : Int) < 9_223_372_036_854_775_808 :=
      Int.lt_of_le_of_lt (by simpa [sourceAmount] using sourceBound) maximumBelowSign
    exact Int.ofNat_lt.mp this
  unfold sourceAmount nativeCAmount signedI64FromWord
  simp [wordBelowSign]

theorem sourceFields_eq_nativeFields_of_monetary (maxMoney : Int)
    (maximumBelowSign : maxMoney < 9_223_372_036_854_775_808) (value : Scalars)
    (oldMoney : sourceMonetary maxMoney value.vpubOld = true)
    (newMoney : sourceMonetary maxMoney value.vpubNew = true) :
    sourceFields value = nativeFields value := by
  unfold sourceFields nativeFields
  rw [sourceAmount_eq_nativeCAmount_of_monetary maxMoney value.vpubOld maximumBelowSign oldMoney,
    sourceAmount_eq_nativeCAmount_of_monetary maxMoney value.vpubNew maximumBelowSign newMoney]

/-- Transport the shared scalar grammar to equal source bytes at identical coordinates. -/
theorem ScalarWireSpec.replace_source {cursor next replacement : Cursor} {value : Scalars}
    (source : ScalarWireSpec cursor value next) (frame : cursor.Replacement next replacement) :
    ScalarWireSpec replacement value { replacement with position := next.position } := by
  rcases source with ⟨afterOld, afterNew, afterAnchor, afterNullifier0, afterNullifier1,
    afterCommitment0, afterCommitment1, afterEphemeral, afterRandom, afterMac0,
    old, new, anchor, nullifier0, nullifier1, commitment0, commitment1, ephemeral,
    random, mac0, mac1⟩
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
  have all := Cursor.Consumes.trans throughMac0 mac1LE.1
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
  obtain ⟨oldFrame, tail⟩ := frame.split oldLE.1.advances (by omega)
  obtain ⟨newFrame, tail⟩ := tail.split newLE.1.advances (by omega)
  obtain ⟨anchorFrame, tail⟩ := tail.split anchorLE.1.advances (by omega)
  obtain ⟨nullifier0Frame, tail⟩ := tail.split nullifier0LE.1.advances (by omega)
  obtain ⟨nullifier1Frame, tail⟩ := tail.split nullifier1LE.1.advances (by omega)
  obtain ⟨commitment0Frame, tail⟩ := tail.split commitment0LE.1.advances (by omega)
  obtain ⟨commitment1Frame, tail⟩ := tail.split commitment1LE.1.advances (by omega)
  obtain ⟨ephemeralFrame, tail⟩ := tail.split ephemeralLE.1.advances (by omega)
  obtain ⟨randomFrame, tail⟩ := tail.split randomLE.1.advances (by omega)
  obtain ⟨mac0Frame, mac1Frame⟩ := tail.split mac0LE.1.advances (by omega)
  exact ⟨_, _, _, _, _, _, _, _, _, _,
    ⟨oldRaw, oldLE.replace_source oldFrame, oldEq⟩,
    ⟨newRaw, newLE.replace_source newFrame, newEq⟩,
    ⟨anchorRaw, anchorLE.replace_source anchorFrame, anchorEq⟩,
    ⟨nullifier0Raw, nullifier0LE.replace_source nullifier0Frame, nullifier0Eq⟩,
    ⟨nullifier1Raw, nullifier1LE.replace_source nullifier1Frame, nullifier1Eq⟩,
    ⟨commitment0Raw, commitment0LE.replace_source commitment0Frame, commitment0Eq⟩,
    ⟨commitment1Raw, commitment1LE.replace_source commitment1Frame, commitment1Eq⟩,
    ⟨ephemeralRaw, ephemeralLE.replace_source ephemeralFrame, ephemeralEq⟩,
    ⟨randomRaw, randomLE.replace_source randomFrame, randomEq⟩,
    ⟨mac0Raw, mac0LE.replace_source mac0Frame, mac0Eq⟩,
    ⟨mac1Raw, mac1LE.replace_source mac1Frame, mac1Eq⟩⟩

private theorem appendLE_prepend (prefixBytes out : ByteArray) (width value : Nat) :
    appendLE (prefixBytes ++ out) width value = prefixBytes ++ appendLE out width value := by
  rw [appendLE_prefix (prefixBytes ++ out), appendLE_prefix out, ByteArray.append_assoc]

/-- Appending the scalar prefix preserves the caller's existing bytes. -/
theorem append_prefix (out : ByteArray) (value : Scalars) :
    append out value = out ++ append ByteArray.empty value := by
  calc
    append out value = append (out ++ ByteArray.empty) value := by simp
    _ = out ++ append ByteArray.empty value := by
      simp only [append, appendUInt64, Hash32.appendWireBytes, appendLE_prepend]

private theorem replayUInt64 {start cursor next : Cursor} {out : ByteArray} {word : UInt64}
    (replay : AppendReplay start cursor out) (source : UInt64WireSpec cursor word next) :
    AppendReplay start next (appendUInt64 out word) := by
  have original := UInt64WireSpec.source_extract source
  obtain ⟨_, le, _⟩ := source
  exact replay.fixed le.1 (appendLE_prefix out 8 word.toNat) original

private theorem replayHash32 {start cursor next : Cursor} {out : ByteArray} {hash : Hash32}
    (replay : AppendReplay start cursor out) (source : Hash32WireSpec cursor hash next) :
    AppendReplay start next (hash.appendWireBytes out) := by
  have original := Hash32WireSpec.source_extract_eq_appendLE source
  obtain ⟨_, le, _⟩ := source
  exact replay.fixed le.1 (appendHash32_prefix out hash) original

/-- The shared scalar writer recovers its exact consumed source interval. -/
theorem ScalarWireSpec.append_reconstruct {cursor next : Cursor} {value : Scalars}
    (source : ScalarWireSpec cursor value next) :
    append ByteArray.empty value = cursor.bytes.extract cursor.position next.position := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _,
    old, new, anchor, nullifier0, nullifier1, commitment0, commitment1,
    ephemeral, random, mac0, mac1⟩ := source
  have words := replayUInt64 (replayUInt64 (AppendReplay.initial cursor) old) new
  have nullifiers := replayHash32 (replayHash32 (replayHash32 words anchor) nullifier0) nullifier1
  have commitments := replayHash32 (replayHash32 nullifiers commitment0) commitment1
  have keys := replayHash32 (replayHash32 commitments ephemeral) random
  have macs := replayHash32 (replayHash32 keys mac0) mac1
  exact macs.original

private theorem uint64_spec_in_frame (out suffix frame : ByteArray) (word : UInt64)
    (frameEq : appendUInt64 out word ++ suffix = frame) :
    UInt64WireSpec
      { bytes := frame, position := out.size, limit := frame.size } word
      { bytes := frame, position := (appendUInt64 out word).size, limit := frame.size } := by
  have bound : word.toNat < 256 ^ 8 := by
    simpa [UInt64.size] using word.toNat_lt_size
  have source := appendLE_spec_with_suffix out 8 word.toNat suffix bound
  have rawFrameEq : appendLE out 8 word.toNat ++ suffix = frame := by
    simpa [appendUInt64] using frameEq
  rw [rawFrameEq] at source
  have sizeEq : (appendUInt64 out word).size + suffix.size = frame.size := by
    simpa [appendUInt64, ByteArray.size_append] using congrArg ByteArray.size frameEq
  refine ⟨word.toNat, ?_, UInt64.ofNat_toNat.symm⟩
  have sourceLimit : out.size + 8 + suffix.size = frame.size := by
    simpa [appendUInt64, appendLE_size] using sizeEq
  simpa [appendUInt64, appendLE_size, sourceLimit] using source

private theorem hash32_spec_in_frame (out suffix frame : ByteArray) (hash : Hash32)
    (frameEq : hash.appendWireBytes out ++ suffix = frame) :
    Hash32WireSpec
      { bytes := frame, position := out.size, limit := frame.size } hash
      { bytes := frame, position := (hash.appendWireBytes out).size, limit := frame.size } := by
  have bound : hash.toNat < 256 ^ 32 := by
    have power : 2 ^ 256 = 256 ^ 32 := by decide
    rw [← power]
    exact hash.isLt
  have source := appendLE_spec_with_suffix out 32 hash.toNat suffix bound
  have rawFrameEq : appendLE out 32 hash.toNat ++ suffix = frame := by
    simpa [Hash32.appendWireBytes] using frameEq
  rw [rawFrameEq] at source
  have sizeEq : (hash.appendWireBytes out).size + suffix.size = frame.size := by
    simpa [Hash32.appendWireBytes, ByteArray.size_append] using congrArg ByteArray.size frameEq
  refine ⟨hash.toNat, ?_, by simp⟩
  have sourceLimit : out.size + 32 + suffix.size = frame.size := by
    simpa [Hash32.appendWireBytes, appendLE_size] using sizeEq
  simpa [Hash32.appendWireBytes, appendLE_size, sourceLimit] using source

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem append_spec_with_suffix (leading suffix : ByteArray) (value : Scalars) :
    ScalarWireSpec
      { bytes := leading ++ append ByteArray.empty value ++ suffix
        position := leading.size
        limit := (leading ++ append ByteArray.empty value ++ suffix).size }
      value
      { bytes := leading ++ append ByteArray.empty value ++ suffix
        position := leading.size + (append ByteArray.empty value).size
        limit := (leading ++ append ByteArray.empty value ++ suffix).size } := by
  rcases value with ⟨old, new, anchor, nullifiers, commitments, ephemeral, random, macs⟩
  rcases nullifiers with ⟨nullifier0, nullifier1⟩
  rcases commitments with ⟨commitment0, commitment1⟩
  rcases macs with ⟨mac0, mac1⟩
  let value : Scalars :=
    ⟨old, new, anchor, (nullifier0, nullifier1), (commitment0, commitment1),
      ephemeral, random, (mac0, mac1)⟩
  let p1 := appendUInt64 leading old
  let p2 := appendUInt64 p1 new
  let p3 := anchor.appendWireBytes p2
  let p4 := nullifier0.appendWireBytes p3
  let p5 := nullifier1.appendWireBytes p4
  let p6 := commitment0.appendWireBytes p5
  let p7 := commitment1.appendWireBytes p6
  let p8 := ephemeral.appendWireBytes p7
  let p9 := random.appendWireBytes p8
  let p10 := mac0.appendWireBytes p9
  let p11 := mac1.appendWireBytes p10
  let frame := p11 ++ suffix
  let newBytes := appendUInt64 ByteArray.empty new
  let anchorBytes := anchor.appendWireBytes ByteArray.empty
  let nullifier0Bytes := nullifier0.appendWireBytes ByteArray.empty
  let nullifier1Bytes := nullifier1.appendWireBytes ByteArray.empty
  let commitment0Bytes := commitment0.appendWireBytes ByteArray.empty
  let commitment1Bytes := commitment1.appendWireBytes ByteArray.empty
  let ephemeralBytes := ephemeral.appendWireBytes ByteArray.empty
  let randomBytes := random.appendWireBytes ByteArray.empty
  let mac0Bytes := mac0.appendWireBytes ByteArray.empty
  let mac1Bytes := mac1.appendWireBytes ByteArray.empty
  let tail10 := mac1Bytes ++ suffix
  let tail9 := mac0Bytes ++ tail10
  let tail8 := randomBytes ++ tail9
  let tail7 := ephemeralBytes ++ tail8
  let tail6 := commitment1Bytes ++ tail7
  let tail5 := commitment0Bytes ++ tail6
  let tail4 := nullifier1Bytes ++ tail5
  let tail3 := nullifier0Bytes ++ tail4
  let tail2 := anchorBytes ++ tail3
  let tail1 := newBytes ++ tail2
  have p11Append : p11 = append leading value := by rfl
  have frameContract : frame = leading ++ append ByteArray.empty value ++ suffix := by
    change p11 ++ suffix = leading ++ append ByteArray.empty value ++ suffix
    rw [p11Append, append_prefix]
  have p2Eq : p2 = p1 ++ newBytes := by
    simpa [p2, newBytes, appendUInt64] using appendLE_prefix p1 8 new.toNat
  have p3Eq : p3 = p2 ++ anchorBytes := by
    simpa [p3, anchorBytes, Hash32.appendWireBytes] using appendLE_prefix p2 32 anchor.toNat
  have p4Eq : p4 = p3 ++ nullifier0Bytes := by
    simpa [p4, nullifier0Bytes, Hash32.appendWireBytes] using appendLE_prefix p3 32 nullifier0.toNat
  have p5Eq : p5 = p4 ++ nullifier1Bytes := by
    simpa [p5, nullifier1Bytes, Hash32.appendWireBytes] using appendLE_prefix p4 32 nullifier1.toNat
  have p6Eq : p6 = p5 ++ commitment0Bytes := by
    simpa [p6, commitment0Bytes, Hash32.appendWireBytes] using appendLE_prefix p5 32 commitment0.toNat
  have p7Eq : p7 = p6 ++ commitment1Bytes := by
    simpa [p7, commitment1Bytes, Hash32.appendWireBytes] using appendLE_prefix p6 32 commitment1.toNat
  have p8Eq : p8 = p7 ++ ephemeralBytes := by
    simpa [p8, ephemeralBytes, Hash32.appendWireBytes] using appendLE_prefix p7 32 ephemeral.toNat
  have p9Eq : p9 = p8 ++ randomBytes := by
    simpa [p9, randomBytes, Hash32.appendWireBytes] using appendLE_prefix p8 32 random.toNat
  have p10Eq : p10 = p9 ++ mac0Bytes := by
    simpa [p10, mac0Bytes, Hash32.appendWireBytes] using appendLE_prefix p9 32 mac0.toNat
  have p11Eq : p11 = p10 ++ mac1Bytes := by
    simpa [p11, mac1Bytes, Hash32.appendWireBytes] using appendLE_prefix p10 32 mac1.toNat
  have previousFrame (before after piece rest : ByteArray)
      (afterEq : after = before ++ piece) (afterFrame : after ++ rest = frame) :
      before ++ (piece ++ rest) = frame := by
    rw [← ByteArray.append_assoc, ← afterEq, afterFrame]
  have p11Frame : p11 ++ suffix = frame := rfl
  have p10Frame : p10 ++ tail10 = frame := by
    simpa [tail10] using (previousFrame p10 p11 mac1Bytes suffix p11Eq p11Frame)
  have p9Frame : p9 ++ tail9 = frame := by
    simpa [tail9] using (previousFrame p9 p10 mac0Bytes tail10 p10Eq p10Frame)
  have p8Frame : p8 ++ tail8 = frame := by
    simpa [tail8] using (previousFrame p8 p9 randomBytes tail9 p9Eq p9Frame)
  have p7Frame : p7 ++ tail7 = frame := by
    simpa [tail7] using (previousFrame p7 p8 ephemeralBytes tail8 p8Eq p8Frame)
  have p6Frame : p6 ++ tail6 = frame := by
    simpa [tail6] using (previousFrame p6 p7 commitment1Bytes tail7 p7Eq p7Frame)
  have p5Frame : p5 ++ tail5 = frame := by
    simpa [tail5] using (previousFrame p5 p6 commitment0Bytes tail6 p6Eq p6Frame)
  have p4Frame : p4 ++ tail4 = frame := by
    simpa [tail4] using (previousFrame p4 p5 nullifier1Bytes tail5 p5Eq p5Frame)
  have p3Frame : p3 ++ tail3 = frame := by
    simpa [tail3] using (previousFrame p3 p4 nullifier0Bytes tail4 p4Eq p4Frame)
  have p2Frame : p2 ++ tail2 = frame := by
    simpa [tail2] using (previousFrame p2 p3 anchorBytes tail3 p3Eq p3Frame)
  have p1Frame : p1 ++ tail1 = frame := by
    simpa [tail1] using (previousFrame p1 p2 newBytes tail2 p2Eq p2Frame)
  let c0 : Cursor := { bytes := frame, position := leading.size, limit := frame.size }
  let c1 : Cursor := { bytes := frame, position := p1.size, limit := frame.size }
  let c2 : Cursor := { bytes := frame, position := p2.size, limit := frame.size }
  let c3 : Cursor := { bytes := frame, position := p3.size, limit := frame.size }
  let c4 : Cursor := { bytes := frame, position := p4.size, limit := frame.size }
  let c5 : Cursor := { bytes := frame, position := p5.size, limit := frame.size }
  let c6 : Cursor := { bytes := frame, position := p6.size, limit := frame.size }
  let c7 : Cursor := { bytes := frame, position := p7.size, limit := frame.size }
  let c8 : Cursor := { bytes := frame, position := p8.size, limit := frame.size }
  let c9 : Cursor := { bytes := frame, position := p9.size, limit := frame.size }
  let c10 : Cursor := { bytes := frame, position := p10.size, limit := frame.size }
  have oldSpec := uint64_spec_in_frame leading tail1 frame old p1Frame
  have newSpec := uint64_spec_in_frame p1 tail2 frame new p2Frame
  have anchorSpec := hash32_spec_in_frame p2 tail3 frame anchor p3Frame
  have nullifier0Spec := hash32_spec_in_frame p3 tail4 frame nullifier0 p4Frame
  have nullifier1Spec := hash32_spec_in_frame p4 tail5 frame nullifier1 p5Frame
  have commitment0Spec := hash32_spec_in_frame p5 tail6 frame commitment0 p6Frame
  have commitment1Spec := hash32_spec_in_frame p6 tail7 frame commitment1 p7Frame
  have ephemeralSpec := hash32_spec_in_frame p7 tail8 frame ephemeral p8Frame
  have randomSpec := hash32_spec_in_frame p8 tail9 frame random p9Frame
  have mac0Spec := hash32_spec_in_frame p9 tail10 frame mac0 p10Frame
  have mac1Spec := hash32_spec_in_frame p10 suffix frame mac1 p11Frame
  have encodedSize : (append leading value).size =
      leading.size + (append ByteArray.empty value).size := by
    rw [append_prefix]
    simp [ByteArray.size_append]
  have nextPosition : p11.size =
      leading.size + (append ByteArray.empty value).size := by
    rw [p11Append, encodedSize]
  have specified : ScalarWireSpec c0 value
      { bytes := frame, position := p11.size, limit := frame.size } := by
    refine ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10,
      oldSpec, newSpec, anchorSpec, nullifier0Spec, nullifier1Spec, commitment0Spec,
      commitment1Spec, ephemeralSpec, randomSpec, mac0Spec, mac1Spec⟩
  rw [← frameContract]
  simpa only [c0, nextPosition] using specified

end Zcash.Pools.Sprout.Fields
