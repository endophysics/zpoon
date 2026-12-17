module

public import Lean.Elab.Tactic.Omega
public import Zcash.Pools.Sprout.Wire.SourceBytesProofs

@[expose] public section

namespace Zcash.Pools.Sprout.Wire

open Zcash.Encoding.Fields
open Zcash.Encoding.Words
open Zcash.Types

attribute [local simp] bind pure Functor.map Except.bind Except.map Except.pure


/-- The native signed adapter preserves the distinguished zero word across the
whole raw `UInt64` domain. -/
theorem nativeCAmount_eq_zero_iff (word : UInt64) :
    nativeCAmount word = 0 ↔ word = 0 := by
  constructor
  · unfold nativeCAmount Zcash.Pools.Sprout.Fields.nativeCAmount signedI64FromWord
    by_cases below : word.toNat < 9_223_372_036_854_775_808
    · intro zero
      have rawZero : word.toNat = 0 := Int.ofNat_eq_zero.mp (by simpa [below] using zero)
      calc
        word = UInt64.ofNat word.toNat := UInt64.ofNat_toNat.symm
        _ = 0 := by rw [rawZero]; rfl
    · intro zero
      have bound : word.toNat < 18_446_744_073_709_551_616 := by
        simpa [UInt64.size] using word.toNat_lt_size
      have lower : 9_223_372_036_854_775_808 ≤ word.toNat := Nat.le_of_not_gt below
      have zero' : (word.toNat : Int) - 18_446_744_073_709_551_616 = 0 := by
        simpa [below] using zero
      omega
  · intro zero
    subst word
    simp [nativeCAmount, Zcash.Pools.Sprout.Fields.nativeCAmount, signedI64FromWord]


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

private theorem bytes_spec_in_frame (out payload suffix frame : ByteArray)
    (frameEq : appendBytes out payload ++ suffix = frame) :
    BytesSpec payload.size
      { bytes := frame, position := out.size, limit := frame.size }
      { start := out.size, stop := (appendBytes out payload).size }
      { bytes := frame, position := (appendBytes out payload).size, limit := frame.size } := by
  have source := appendBytes_spec_with_suffix out payload suffix
  rw [frameEq] at source
  have sizeEq : (appendBytes out payload).size + suffix.size = frame.size := by
    simpa [ByteArray.size_append] using congrArg ByteArray.size frameEq
  simpa [sizeEq] using source

-- Any well-formed raw JoinSplit writer has an independent source witness at an
-- arbitrary byte-array interval, leaving leading and suffix bytes outside it.
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem wireSpec_append_with_suffix (leading suffix : ByteArray) (value : Value)
    (wellFormed : value.WellFormed) :
    WireSpec
      { bytes := leading ++ append ByteArray.empty value ++ suffix
        position := leading.size
        limit := (leading ++ append ByteArray.empty value ++ suffix).size }
      value
      { bytes := leading ++ append ByteArray.empty value ++ suffix
        position := leading.size + (append ByteArray.empty value).size
        limit := (leading ++ append ByteArray.empty value ++ suffix).size } := by
  rcases value with ⟨old, new, anchor, nullifiers, commitments, ephemeral, random, macs,
    proof, ciphertexts⟩
  rcases nullifiers with ⟨nullifier0, nullifier1⟩
  rcases commitments with ⟨commitment0, commitment1⟩
  rcases macs with ⟨mac0, mac1⟩
  rcases ciphertexts with ⟨ciphertext0, ciphertext1⟩
  rcases wellFormed with ⟨proofLength, ciphertext0Length, ciphertext1Length⟩
  let value : Value :=
    ⟨old, new, anchor, (nullifier0, nullifier1), (commitment0, commitment1),
      ephemeral, random, (mac0, mac1), proof, (ciphertext0, ciphertext1)⟩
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
  let p12 := p11.fastAppend proof
  let p13 := p12.fastAppend ciphertext0
  let p14 := p13.fastAppend ciphertext1
  let frame := p14 ++ suffix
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
  let tail13 := ciphertext1 ++ suffix
  let tail12 := ciphertext0 ++ tail13
  let tail11 := proof ++ tail12
  let tail10 := mac1Bytes ++ tail11
  let tail9 := mac0Bytes ++ tail10
  let tail8 := randomBytes ++ tail9
  let tail7 := ephemeralBytes ++ tail8
  let tail6 := commitment1Bytes ++ tail7
  let tail5 := commitment0Bytes ++ tail6
  let tail4 := nullifier1Bytes ++ tail5
  let tail3 := nullifier0Bytes ++ tail4
  let tail2 := anchorBytes ++ tail3
  let tail1 := newBytes ++ tail2
  have p14Append : p14 = append leading value := by rfl
  have frameContract : frame = leading ++ append ByteArray.empty value ++ suffix := by
    change p14 ++ suffix = leading ++ append ByteArray.empty value ++ suffix
    rw [p14Append, append_prefix]
  have p2Eq : p2 = p1 ++ newBytes := by
    simpa [p2, newBytes, appendUInt64] using appendLE_prefix p1 8 new.toNat
  have p3Eq : p3 = p2 ++ anchorBytes := by
    simpa [p3, anchorBytes, Hash32.appendWireBytes] using appendLE_prefix p2 32 anchor.toNat
  have p4Eq : p4 = p3 ++ nullifier0Bytes := by
    simpa [p4, nullifier0Bytes, Hash32.appendWireBytes] using
      appendLE_prefix p3 32 nullifier0.toNat
  have p5Eq : p5 = p4 ++ nullifier1Bytes := by
    simpa [p5, nullifier1Bytes, Hash32.appendWireBytes] using
      appendLE_prefix p4 32 nullifier1.toNat
  have p6Eq : p6 = p5 ++ commitment0Bytes := by
    simpa [p6, commitment0Bytes, Hash32.appendWireBytes] using
      appendLE_prefix p5 32 commitment0.toNat
  have p7Eq : p7 = p6 ++ commitment1Bytes := by
    simpa [p7, commitment1Bytes, Hash32.appendWireBytes] using
      appendLE_prefix p6 32 commitment1.toNat
  have p8Eq : p8 = p7 ++ ephemeralBytes := by
    simpa [p8, ephemeralBytes, Hash32.appendWireBytes] using
      appendLE_prefix p7 32 ephemeral.toNat
  have p9Eq : p9 = p8 ++ randomBytes := by
    simpa [p9, randomBytes, Hash32.appendWireBytes] using appendLE_prefix p8 32 random.toNat
  have p10Eq : p10 = p9 ++ mac0Bytes := by
    simpa [p10, mac0Bytes, Hash32.appendWireBytes] using appendLE_prefix p9 32 mac0.toNat
  have p11Eq : p11 = p10 ++ mac1Bytes := by
    simpa [p11, mac1Bytes, Hash32.appendWireBytes] using appendLE_prefix p10 32 mac1.toNat
  have p12Eq : p12 = p11 ++ proof := by simp [p12, ByteArray.fastAppend_eq]
  have p13Eq : p13 = p12 ++ ciphertext0 := by simp [p13, ByteArray.fastAppend_eq]
  have p14Eq : p14 = p13 ++ ciphertext1 := by simp [p14, ByteArray.fastAppend_eq]
  have previousFrame (before after piece rest : ByteArray)
      (afterEq : after = before ++ piece) (afterFrame : after ++ rest = frame) :
      before ++ (piece ++ rest) = frame := by
    rw [← ByteArray.append_assoc, ← afterEq, afterFrame]
  have p14Frame : p14 ++ suffix = frame := rfl
  have p13Frame : p13 ++ tail13 = frame := by
    simpa [tail13] using (previousFrame p13 p14 ciphertext1 suffix p14Eq p14Frame)
  have p12Frame : p12 ++ tail12 = frame := by
    simpa [tail12] using (previousFrame p12 p13 ciphertext0 tail13 p13Eq p13Frame)
  have p11Frame : p11 ++ tail11 = frame := by
    simpa [tail11] using (previousFrame p11 p12 proof tail12 p12Eq p12Frame)
  have p10Frame : p10 ++ tail10 = frame := by
    simpa [tail10] using (previousFrame p10 p11 mac1Bytes tail11 p11Eq p11Frame)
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
  let c11 : Cursor := { bytes := frame, position := p11.size, limit := frame.size }
  let c12 : Cursor := { bytes := frame, position := p12.size, limit := frame.size }
  let c13 : Cursor := { bytes := frame, position := p13.size, limit := frame.size }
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
  have mac1Spec := hash32_spec_in_frame p10 tail11 frame mac1 p11Frame
  have proofSpec := bytes_spec_in_frame p11 proof tail12 frame p12Frame
  have ciphertext0Spec := bytes_spec_in_frame p12 ciphertext0 tail13 frame p13Frame
  have ciphertext1Spec := bytes_spec_in_frame p13 ciphertext1 suffix frame p14Frame
  have proofSpec' : BytesSpec proofBytes c11
      { start := p11.size, stop := p12.size } c12 := by
    simpa [c11, c12, p12, appendBytes, ByteArray.fastAppend_eq, proofLength, proofBytes] using proofSpec
  have ciphertext0Spec' : BytesSpec ciphertextBytes c12
      { start := p12.size, stop := p13.size } c13 := by
    simpa [c12, c13, p13, appendBytes, ByteArray.fastAppend_eq, ciphertext0Length,
      ciphertextBytes] using ciphertext0Spec
  have ciphertext1Spec' : BytesSpec ciphertextBytes c13
      { start := p13.size, stop := p14.size }
      { bytes := frame, position := p14.size, limit := frame.size } := by
    simpa [c13, p14, appendBytes, ByteArray.fastAppend_eq, ciphertext1Length,
      ciphertextBytes] using ciphertext1Spec
  let view : View :=
    { span := { start := leading.size, stop := p14.size }
      vpubOld := old
      vpubNew := new
      anchor := anchor
      nullifiers := (nullifier0, nullifier1)
      commitments := (commitment0, commitment1)
      ephemeralKey := ephemeral
      randomSeed := random
      macs := (mac0, mac1) }
  have p11Position : p11.size = leading.size + 304 := by
    simp [p11, p10, p9, p8, p7, p6, p5, p4, p3, p2, p1,
      appendUInt64, Hash32.appendWireBytes, appendLE_size]
  have p12Position : p12.size = leading.size + 600 := by
    simp [p12, ByteArray.fastAppend_eq, ByteArray.size_append, p11Position, proofLength, proofBytes]
  have p13Position : p13.size = leading.size + 1201 := by
    simp [p13, ByteArray.fastAppend_eq, ByteArray.size_append, p12Position, ciphertext0Length,
      ciphertextBytes]
  have p14Position : p14.size = leading.size + 1802 := by
    simp [p14, ByteArray.fastAppend_eq, ByteArray.size_append, p13Position, ciphertext1Length,
      ciphertextBytes]
  have proofSpanEq : view.proofSpan = { start := p11.size, stop := p12.size } := by
    simp [view, View.proofSpan, p11Position, p12Position]
  have ciphertext0SpanEq : view.firstCiphertextSpan = { start := p12.size, stop := p13.size } := by
    simp [view, View.firstCiphertextSpan, p12Position, p13Position]
  have ciphertext1SpanEq : view.secondCiphertextSpan = { start := p13.size, stop := p14.size } := by
    simp [view, View.secondCiphertextSpan, p13Position, p14Position]
  have encodedSize : (append leading value).size =
      leading.size + (append ByteArray.empty value).size := by
    rw [append_prefix]
    simp [ByteArray.size_append]
  have nextPosition : p14.size =
      leading.size + (append ByteArray.empty value).size := by
    rw [p14Append, encodedSize]
  have specified : ViewWireSpec
      c0 view
      { bytes := frame, position := p14.size, limit := frame.size } := by
    refine ⟨rfl, rfl, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13,
      oldSpec, newSpec, anchorSpec, nullifier0Spec, nullifier1Spec, commitment0Spec,
      commitment1Spec, ephemeralSpec, randomSpec, mac0Spec, mac1Spec, ?_, ?_, ?_⟩
    · rw [proofSpanEq]
      exact proofSpec'
    · rw [ciphertext0SpanEq]
      exact ciphertext0Spec'
    · rw [ciphertext1SpanEq]
      exact ciphertext1Spec'
  refine ⟨view, ?_, ?_⟩
  · rw [← frameContract]
    simpa only [c0, nextPosition] using specified
  · have proofFrame : frame = p11 ++ (proof ++ tail12) := by
      calc
        frame = p11 ++ tail11 := p11Frame.symm
        _ = p11 ++ (proof ++ tail12) := rfl
    have ciphertext0Frame : frame = p12 ++ (ciphertext0 ++ tail13) := by
      calc
        frame = p12 ++ tail12 := p12Frame.symm
        _ = p12 ++ (ciphertext0 ++ tail13) := rfl
    have ciphertext1Frame : frame = p13 ++ (ciphertext1 ++ suffix) := by
      calc
        frame = p13 ++ tail13 := p13Frame.symm
        _ = p13 ++ (ciphertext1 ++ suffix) := rfl
    have proofTail :
        (p11 ++ (proof ++ tail12)).extract p11.size p12.size = proof := by
      calc
        (p11 ++ (proof ++ tail12)).extract p11.size p12.size =
            (proof ++ tail12).extract 0 proof.size := by
          simpa only [p12Eq, Nat.add_zero, ByteArray.size_append] using
            ByteArray.extract_append_size_add (a := p11) (b := proof ++ tail12) (i := 0)
              (j := proof.size)
        _ = proof := ByteArray.extract_append_eq_left (a := proof) (b := tail12) rfl
    have proofExtract : ({ start := p11.size, stop := p12.size } : Span).extract frame = proof := by
      have fromFrame := congrArg (fun bytes => bytes.extract p11.size p12.size) proofFrame
      simpa only [Span.extract] using fromFrame.trans proofTail
    have ciphertext0Tail :
        (p12 ++ (ciphertext0 ++ tail13)).extract p12.size p13.size = ciphertext0 := by
      calc
        (p12 ++ (ciphertext0 ++ tail13)).extract p12.size p13.size =
            (ciphertext0 ++ tail13).extract 0 ciphertext0.size := by
          simpa only [p13Eq, Nat.add_zero, ByteArray.size_append] using
            ByteArray.extract_append_size_add (a := p12) (b := ciphertext0 ++ tail13) (i := 0)
              (j := ciphertext0.size)
        _ = ciphertext0 :=
          ByteArray.extract_append_eq_left (a := ciphertext0) (b := tail13) rfl
    have ciphertext0Extract :
        ({ start := p12.size, stop := p13.size } : Span).extract frame = ciphertext0 := by
      have fromFrame := congrArg (fun bytes => bytes.extract p12.size p13.size) ciphertext0Frame
      simpa only [Span.extract] using fromFrame.trans ciphertext0Tail
    have ciphertext1Tail :
        (p13 ++ (ciphertext1 ++ suffix)).extract p13.size p14.size = ciphertext1 := by
      calc
        (p13 ++ (ciphertext1 ++ suffix)).extract p13.size p14.size =
            (ciphertext1 ++ suffix).extract 0 ciphertext1.size := by
          simpa only [p14Eq, Nat.add_zero, ByteArray.size_append] using
            ByteArray.extract_append_size_add (a := p13) (b := ciphertext1 ++ suffix) (i := 0)
              (j := ciphertext1.size)
        _ = ciphertext1 :=
          ByteArray.extract_append_eq_left (a := ciphertext1) (b := suffix) rfl
    have ciphertext1Extract :
        ({ start := p13.size, stop := p14.size } : Span).extract frame = ciphertext1 := by
      have fromFrame := congrArg (fun bytes => bytes.extract p13.size p14.size) ciphertext1Frame
      simpa only [Span.extract] using fromFrame.trans ciphertext1Tail
    rw [← frameContract]
    unfold View.materialize
    rw [proofSpanEq, ciphertext0SpanEq, ciphertext1SpanEq,
      proofExtract, ciphertext0Extract, ciphertext1Extract]

/-- Exact framing reads back every independently supplied value-level source
witness whose endpoint is the bounded cursor limit. -/
theorem readExact_of_wireSpec {cursor : Cursor} {value : Value}
    (specified : WireSpec cursor value { cursor with position := cursor.limit }) :
    ∃ view, readExact cursor = .ok view ∧ View.materialize cursor.bytes view = value := by
  rcases specified with ⟨view, source, materialized⟩
  refine ⟨view, (readExact_iff cursor view).mpr ?_, materialized⟩
  simpa using source

/-- A successful checked encoding has an exact parser readback witness. -/
theorem readExact_of_encode (value : Value) (bytes : ByteArray)
    (encoded : encode value = some bytes) :
    ∃ view,
      readExact { bytes, position := 0, limit := bytes.size } = .ok view ∧
        View.materialize bytes view = value := by
  rcases (encode_eq_some_iff value bytes).mp encoded with ⟨wellFormed, bytesEq⟩
  subst bytes
  exact readExact_of_wireSpec (by
    simpa only [ByteArray.empty_append, ByteArray.append_empty, ByteArray.size_empty,
      Nat.zero_add] using
      (wireSpec_append_with_suffix ByteArray.empty ByteArray.empty value wellFormed))

/-- Recover every source view in a counted list without changing its order,
the shared backing buffer, or any materialized opaque bytes. -/
theorem counted_views {cursor next : Cursor} {values : List Value}
    (source : CountedSpec WireSpec cursor values next) :
    ∃ views, CountedSpec ViewWireSpec cursor views next ∧
      views.map (View.materialize cursor.bytes) = values :=
  CountedSpec.unmaterialize source View.materialize elementMinimum (fun h => h)

end Zcash.Pools.Sprout.Wire
