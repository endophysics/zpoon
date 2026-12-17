module

public import Lean.Elab.Tactic.Omega
public import Zcash.Pools.Orchard.WireV5.Proofs

@[expose] public section

namespace Zcash.Pools.Orchard.WireV5

open Zcash.Encoding.Fields Zcash.Encoding.Words Zcash.Types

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

private theorem le_spec_in_frame (out suffix frame : ByteArray) (width value : Nat)
    (bounded : value < 256 ^ width) (frameEq : appendLE out width value ++ suffix = frame) :
    LESpec width
      { bytes := frame, position := out.size, limit := frame.size }
      value
      { bytes := frame, position := (appendLE out width value).size, limit := frame.size } := by
  have source := appendLE_spec_with_suffix out width value suffix bounded
  rw [frameEq] at source
  have sizeEq : (appendLE out width value).size + suffix.size = frame.size := by
    simpa [ByteArray.size_append] using congrArg ByteArray.size frameEq
  rw [sizeEq] at source
  simpa only [appendLE_size] using source

private theorem i64_spec_in_frame (out suffix frame : ByteArray) (value : Int)
    (bounded : I64InRange value) (frameEq : appendI64 out value ++ suffix = frame) :
    I64Spec
      { bytes := frame, position := out.size, limit := frame.size }
      value
      { bytes := frame, position := (appendI64 out value).size, limit := frame.size } := by
  have source := appendI64_spec_with_suffix out value suffix bounded
  rw [frameEq] at source
  have sizeEq : (appendI64 out value).size + suffix.size = frame.size := by
    simpa [ByteArray.size_append] using congrArg ByteArray.size frameEq
  rw [sizeEq] at source
  simpa only [appendI64_size] using source

private theorem varbytes_spec_in_frame (out payload suffix frame : ByteArray)
    (bounded : payload.size ≤ maxCompactSize64)
    (frameEq : appendVarBytes out payload ++ suffix = frame) :
    ∃ span,
      VarBytesSpec
        { bytes := frame, position := out.size, limit := frame.size }
        span
        { bytes := frame, position := (appendVarBytes out payload).size, limit := frame.size } ∧
          span.extract frame = payload := by
  have source := appendVarBytes_spec_with_suffix out payload suffix bounded
  dsimp at source
  rw [frameEq] at source
  have sizeEq : (appendVarBytes out payload).size + suffix.size = frame.size := by
    simpa [ByteArray.size_append] using congrArg ByteArray.size frameEq
  rw [sizeEq] at source
  rcases source with ⟨specified, extracted⟩
  exact ⟨_, specified, extracted⟩

private theorem span_extract_appended (leading payload suffix : ByteArray) :
    ({ start := leading.size, stop := (leading ++ payload).size } : Span).extract
      (leading ++ (payload ++ suffix)) = payload := by
  change (leading ++ (payload ++ suffix)).extract leading.size (leading ++ payload).size = payload
  calc
    (leading ++ (payload ++ suffix)).extract leading.size (leading ++ payload).size =
        (payload ++ suffix).extract 0 payload.size := by
      simpa [ByteArray.size_append] using
        ByteArray.extract_append_size_add (a := leading) (b := payload ++ suffix) (i := 0)
          (j := payload.size)
    _ = payload := ByteArray.extract_append_eq_left (a := payload) (b := suffix) rfl

private theorem listAll_member {α : Type} {predicate : α → Prop} {values : List α}
    (all : ListAll predicate values) {value : α} (member : value ∈ values) : predicate value := by
  induction values with
  | nil => simp at member
  | cons first rest induction =>
      rcases all with ⟨firstAll, restAll⟩
      simp only [List.mem_cons] at member
      rcases member with rfl | member
      · exact firstAll
      · exact induction restAll member

namespace Action


/-- Every width-valid V5 Orchard action has the independent source grammar at
an arbitrary position, with leading and trailing bytes outside its interval. -/
theorem append_value_spec_with_suffix (leading suffix : ByteArray) (value : Value)
    (wellFormed : value.WellFormed) :
    WireSpec
      { bytes := leading ++ append ByteArray.empty value ++ suffix
        position := leading.size
        limit := (leading ++ append ByteArray.empty value ++ suffix).size }
      value
      { bytes := leading ++ append ByteArray.empty value ++ suffix
        position := leading.size + (append ByteArray.empty value).size
        limit := (leading ++ append ByteArray.empty value ++ suffix).size } := by
  rcases value with ⟨cv, nullifier, rk, cmx, ephemeralKey, encCiphertext, outCiphertext⟩
  rcases wellFormed with ⟨encLength, outLength⟩
  let value : Value := ⟨cv, nullifier, rk, cmx, ephemeralKey, encCiphertext, outCiphertext⟩
  let p1 := cv.appendWireBytes leading
  let p2 := nullifier.appendWireBytes p1
  let p3 := rk.appendWireBytes p2
  let p4 := cmx.appendWireBytes p3
  let p5 := ephemeralKey.appendWireBytes p4
  let p6 := p5.fastAppend encCiphertext
  let p7 := p6.fastAppend outCiphertext
  let frame := p7 ++ suffix
  let nullifierBytes := nullifier.appendWireBytes ByteArray.empty
  let rkBytes := rk.appendWireBytes ByteArray.empty
  let cmxBytes := cmx.appendWireBytes ByteArray.empty
  let ephemeralBytes := ephemeralKey.appendWireBytes ByteArray.empty
  let tail6 := outCiphertext ++ suffix
  let tail5 := encCiphertext ++ tail6
  let tail4 := ephemeralBytes ++ tail5
  let tail3 := cmxBytes ++ tail4
  let tail2 := rkBytes ++ tail3
  let tail1 := nullifierBytes ++ tail2
  have p7Append : p7 = append leading value := by rfl
  have frameContract : frame = leading ++ append ByteArray.empty value ++ suffix := by
    change p7 ++ suffix = leading ++ append ByteArray.empty value ++ suffix
    rw [p7Append, append_prefix]
  have p2Eq : p2 = p1 ++ nullifierBytes := by
    simpa [p2, nullifierBytes, Hash32.appendWireBytes] using appendLE_prefix p1 32 nullifier.toNat
  have p3Eq : p3 = p2 ++ rkBytes := by
    simpa [p3, rkBytes, Hash32.appendWireBytes] using appendLE_prefix p2 32 rk.toNat
  have p4Eq : p4 = p3 ++ cmxBytes := by
    simpa [p4, cmxBytes, Hash32.appendWireBytes] using appendLE_prefix p3 32 cmx.toNat
  have p5Eq : p5 = p4 ++ ephemeralBytes := by
    simpa [p5, ephemeralBytes, Hash32.appendWireBytes] using appendLE_prefix p4 32 ephemeralKey.toNat
  have p6Eq : p6 = p5 ++ encCiphertext := by simp [p6, ByteArray.fastAppend_eq]
  have p7Eq : p7 = p6 ++ outCiphertext := by simp [p7, ByteArray.fastAppend_eq]
  have previousFrame (before after piece rest : ByteArray)
      (afterEq : after = before ++ piece) (afterFrame : after ++ rest = frame) :
      before ++ (piece ++ rest) = frame := by
    rw [← ByteArray.append_assoc, ← afterEq, afterFrame]
  have p7Frame : p7 ++ suffix = frame := rfl
  have p6Frame : p6 ++ tail6 = frame := by
    simpa [tail6] using (previousFrame p6 p7 outCiphertext suffix p7Eq p7Frame)
  have p5Frame : p5 ++ tail5 = frame := by
    simpa [tail5] using (previousFrame p5 p6 encCiphertext tail6 p6Eq p6Frame)
  have p4Frame : p4 ++ tail4 = frame := by
    simpa [tail4] using (previousFrame p4 p5 ephemeralBytes tail5 p5Eq p5Frame)
  have p3Frame : p3 ++ tail3 = frame := by
    simpa [tail3] using (previousFrame p3 p4 cmxBytes tail4 p4Eq p4Frame)
  have p2Frame : p2 ++ tail2 = frame := by
    simpa [tail2] using (previousFrame p2 p3 rkBytes tail3 p3Eq p3Frame)
  have p1Frame : p1 ++ tail1 = frame := by
    simpa [tail1] using (previousFrame p1 p2 nullifierBytes tail2 p2Eq p2Frame)
  let c0 : Cursor := { bytes := frame, position := leading.size, limit := frame.size }
  let c1 : Cursor := { bytes := frame, position := p1.size, limit := frame.size }
  let c2 : Cursor := { bytes := frame, position := p2.size, limit := frame.size }
  let c3 : Cursor := { bytes := frame, position := p3.size, limit := frame.size }
  let c4 : Cursor := { bytes := frame, position := p4.size, limit := frame.size }
  let c5 : Cursor := { bytes := frame, position := p5.size, limit := frame.size }
  let c6 : Cursor := { bytes := frame, position := p6.size, limit := frame.size }
  have cvSpec := hash32_spec_in_frame leading tail1 frame cv p1Frame
  have nullifierSpec := hash32_spec_in_frame p1 tail2 frame nullifier p2Frame
  have rkSpec := hash32_spec_in_frame p2 tail3 frame rk p3Frame
  have cmxSpec := hash32_spec_in_frame p3 tail4 frame cmx p4Frame
  have ephemeralSpec := hash32_spec_in_frame p4 tail5 frame ephemeralKey p5Frame
  have encSpec := bytes_spec_in_frame p5 encCiphertext tail6 frame p6Frame
  have outSpec := bytes_spec_in_frame p6 outCiphertext suffix frame p7Frame
  have encSpec' : BytesSpec encCiphertextBytes c5 { start := p5.size, stop := p6.size } c6 := by
    simpa [c5, c6, p6, appendBytes, ByteArray.fastAppend_eq, encLength, encCiphertextBytes] using encSpec
  have outSpec' : BytesSpec outCiphertextBytes c6 { start := p6.size, stop := p7.size }
      { bytes := frame, position := p7.size, limit := frame.size } := by
    simpa [c6, p7, appendBytes, ByteArray.fastAppend_eq, outLength, outCiphertextBytes] using outSpec
  let view : View :=
    { span := { start := leading.size, stop := p7.size }
      cv, nullifier, rk, cmx, ephemeralKey
      encCiphertext := { start := p5.size, stop := p6.size }
      outCiphertext := { start := p6.size, stop := p7.size } }
  have encodedSize : (append leading value).size =
      leading.size + (append ByteArray.empty value).size := by
    rw [append_prefix]
    simp [ByteArray.size_append]
  have nextPosition : p7.size = leading.size + (append ByteArray.empty value).size := by
    rw [p7Append, encodedSize]
  have specified : ViewWireSpec c0 view
      { bytes := frame, position := p7.size, limit := frame.size } := by
    refine ⟨rfl, rfl, c1, c2, c3, c4, c5, c6, cvSpec, nullifierSpec, rkSpec, cmxSpec,
      ephemeralSpec, ?_, ?_⟩
    · exact encSpec'
    · exact outSpec'
  have encFrame : frame = p5 ++ (encCiphertext ++ tail6) := by
    calc
      frame = p5 ++ tail5 := p5Frame.symm
      _ = p5 ++ (encCiphertext ++ tail6) := rfl
  have outFrame : frame = p6 ++ (outCiphertext ++ suffix) := by
    calc
      frame = p6 ++ tail6 := p6Frame.symm
      _ = p6 ++ (outCiphertext ++ suffix) := rfl
  have encExtract : ({ start := p5.size, stop := p6.size } : Span).extract frame = encCiphertext := by
    rw [encFrame]
    simpa [p6Eq] using span_extract_appended p5 encCiphertext tail6
  have outExtract : ({ start := p6.size, stop := p7.size } : Span).extract frame = outCiphertext := by
    rw [outFrame]
    simpa [p7Eq] using span_extract_appended p6 outCiphertext suffix
  refine ⟨view, ?_, ?_⟩
  · rw [← frameContract]
    simpa only [c0, nextPosition] using specified
  · rw [← frameContract]
    unfold View.materialize
    rw [encExtract, outExtract]

theorem counted_views {cursor next : Cursor} {values : List Value}
    (source : CountedSpec WireSpec cursor values next) :
    ∃ views, CountedSpec ViewWireSpec cursor views next ∧
      views.map (View.materialize cursor.bytes) = values :=
  CountedSpec.unmaterialize source View.materialize elementMinimum (fun h => h)

end Action

namespace Tail

private def SignatureValueWireSpec (cursor : Cursor) (value : ByteArray) (next : Cursor) : Prop :=
  ∃ span, BytesSpec actionSigBytes cursor span next ∧ span.extract cursor.bytes = value

private theorem signatureSteps_views {count : Nat} {cursor next : Cursor} {values : List ByteArray}
    (source : Steps SignatureValueWireSpec count cursor values next) :
    ∃ spans, Steps (fun first span last => BytesSpec actionSigBytes first span last)
      count cursor spans next ∧ spans.map (·.extract cursor.bytes) = values := by
  induction source with
  | nil =>
      exact ⟨[], .nil _, rfl⟩
  | cons head tail induction =>
      rcases head with ⟨span, spanSource, spanValue⟩
      rcases induction with ⟨spans, spansSource, valuesEq⟩
      rw [spanSource.1.bytes_eq] at valuesEq
      exact ⟨span :: spans, .cons spanSource spansSource, by simp [spanValue, valuesEq]⟩

private theorem fastAppend_element_spec :
    AppendElementSpec (fun destination (signature : ByteArray) => destination.fastAppend signature)
      (fun signature => signature) := by
  intro destination signature
  simp [ByteArray.fastAppend_eq]

private theorem listAll_member {α : Type} {predicate : α → Prop} {values : List α}
    (all : ListAll predicate values) {value : α} (member : value ∈ values) : predicate value := by
  induction values with
  | nil => simp at member
  | cons first rest induction =>
      rcases all with ⟨firstAll, restAll⟩
      simp only [List.mem_cons] at member
      rcases member with rfl | member
      · exact firstAll
      · exact induction restAll member

private theorem signature_value_spec_with_suffix (leading suffix : ByteArray) (signature : ByteArray)
    (width : signature.size = actionSigBytes) :
    SignatureValueWireSpec
      { bytes := leading ++ signature ++ suffix, position := leading.size,
        limit := (leading ++ signature ++ suffix).size }
      signature
      { bytes := leading ++ signature ++ suffix, position := leading.size + signature.size,
        limit := (leading ++ signature ++ suffix).size } := by
  refine ⟨{ start := leading.size, stop := (appendBytes leading signature).size }, ?_, ?_⟩
  · simpa [appendBytes, ByteArray.fastAppend_eq, width] using
      (appendBytes_spec_with_suffix leading signature suffix)
  · simpa only [ByteArray.append_assoc, appendBytes, ByteArray.fastAppend_eq] using
      (span_extract_appended leading signature suffix)

/-- Tail writes extend their accumulator without changing its leading bytes. -/
theorem append_prefix (leading : ByteArray) (value : Value) :
    append leading value = leading ++ append ByteArray.empty value := by
  rcases value with ⟨flags, balance, anchor, proof, actionSigs, bindingSig⟩
  let l1 := appendLE leading 1 flags.toNat
  let l2 := appendI64 l1 balance
  let l3 := anchor.appendWireBytes l2
  let l4 := appendVarBytes l3 proof
  let l5 := appendElements (fun destination signature => destination.fastAppend signature) l4 actionSigs
  let l6 := l5.fastAppend bindingSig
  let e1 := appendLE ByteArray.empty 1 flags.toNat
  let e2 := appendI64 e1 balance
  let e3 := anchor.appendWireBytes e2
  let e4 := appendVarBytes e3 proof
  let e5 := appendElements (fun destination signature => destination.fastAppend signature) e4 actionSigs
  let e6 := e5.fastAppend bindingSig
  have h1 : l1 = leading ++ e1 := by
    exact appendLE_prefix leading 1 flags.toNat
  have h2 : l2 = leading ++ e2 := by
    dsimp [l2, e2]
    rw [h1, appendI64_prefix (leading ++ e1) balance, appendI64_prefix e1 balance,
      ByteArray.append_assoc]
  have h3 : l3 = leading ++ e3 := by
    dsimp [l3, e3]
    simp only [Hash32.appendWireBytes]
    rw [h2, appendLE_prefix (leading ++ e2) 32 anchor.toNat,
      appendLE_prefix e2 32 anchor.toNat, ByteArray.append_assoc]
  have h4 : l4 = leading ++ e4 := by
    dsimp [l4, e4]
    rw [h3, appendVarBytes_prefix (leading ++ e3) proof, appendVarBytes_prefix e3 proof,
      ByteArray.append_assoc]
  have h5 : l5 = leading ++ e5 := by
    dsimp [l5, e5]
    rw [h4,
      appendElements_prefix (fun destination signature => destination.fastAppend signature)
        (fun signature => signature) fastAppend_element_spec (leading ++ e4) actionSigs,
      appendElements_prefix (fun destination signature => destination.fastAppend signature)
        (fun signature => signature) fastAppend_element_spec e4 actionSigs,
      ByteArray.append_assoc]
  have h6 : l6 = leading ++ e6 := by
    dsimp [l6, e6]
    rw [h5]
    simp [ByteArray.fastAppend_eq, ByteArray.append_assoc]
  change l6 = leading ++ e6
  exact h6

/-- Every representation-valid present V5 Orchard tail has its independent
source grammar at an arbitrary position, including each externally counted
authorization signature in order. -/
theorem append_value_spec_with_suffix (leading suffix : ByteArray) (actionCount : Nat) (value : Value)
    (wellFormed : value.WellFormed actionCount) :
    WireSpec actionCount
      { bytes := leading ++ append ByteArray.empty value ++ suffix
        position := leading.size
        limit := (leading ++ append ByteArray.empty value ++ suffix).size }
      value
      { bytes := leading ++ append ByteArray.empty value ++ suffix
        position := leading.size + (append ByteArray.empty value).size
        limit := (leading ++ append ByteArray.empty value ++ suffix).size } := by
  rcases value with ⟨flags, balance, anchor, proof, actionSigs, bindingSig⟩
  rcases wellFormed with ⟨balanceBound, proofBound, actionSigCount, actionSigWidths, bindingSigWidth⟩
  let value : Value := ⟨flags, balance, anchor, proof, actionSigs, bindingSig⟩
  let p1 := appendLE leading 1 flags.toNat
  let p2 := appendI64 p1 balance
  let p3 := anchor.appendWireBytes p2
  let p4 := appendVarBytes p3 proof
  let p5 := appendElements (fun destination signature => destination.fastAppend signature) p4 actionSigs
  let p6 := p5.fastAppend bindingSig
  let frame := p6 ++ suffix
  let balanceBytes := appendI64 ByteArray.empty balance
  let anchorBytes := anchor.appendWireBytes ByteArray.empty
  let proofBytes := appendVarBytes ByteArray.empty proof
  let signatureBytes :=
    appendElements (fun destination signature => destination.fastAppend signature) ByteArray.empty actionSigs
  let tail5 := bindingSig ++ suffix
  let tail4 := signatureBytes ++ tail5
  let tail3 := proofBytes ++ tail4
  let tail2 := anchorBytes ++ tail3
  let tail1 := balanceBytes ++ tail2
  have p6Append : p6 = append leading value := by rfl
  have frameContract : frame = leading ++ append ByteArray.empty value ++ suffix := by
    change p6 ++ suffix = leading ++ append ByteArray.empty value ++ suffix
    rw [p6Append, append_prefix]
  have p2Eq : p2 = p1 ++ balanceBytes := by
    simpa [p2, balanceBytes] using appendI64_prefix p1 balance
  have p3Eq : p3 = p2 ++ anchorBytes := by
    simpa [p3, anchorBytes, Hash32.appendWireBytes] using appendLE_prefix p2 32 anchor.toNat
  have p4Eq : p4 = p3 ++ proofBytes := by
    simpa [p4, proofBytes] using appendVarBytes_prefix p3 proof
  have p5Eq : p5 = p4 ++ signatureBytes := by
    simpa [p5, signatureBytes] using
      appendElements_prefix (fun destination signature => destination.fastAppend signature)
        (fun signature => signature) fastAppend_element_spec p4 actionSigs
  have p6Eq : p6 = p5 ++ bindingSig := by simp [p6, ByteArray.fastAppend_eq]
  have previousFrame (before after piece rest : ByteArray)
      (afterEq : after = before ++ piece) (afterFrame : after ++ rest = frame) :
      before ++ (piece ++ rest) = frame := by
    rw [← ByteArray.append_assoc, ← afterEq, afterFrame]
  have p6Frame : p6 ++ suffix = frame := rfl
  have p5Frame : p5 ++ tail5 = frame := by
    simpa [tail5] using (previousFrame p5 p6 bindingSig suffix p6Eq p6Frame)
  have p4Frame : p4 ++ tail4 = frame := by
    simpa [tail4] using (previousFrame p4 p5 signatureBytes tail5 p5Eq p5Frame)
  have p3Frame : p3 ++ tail3 = frame := by
    simpa [tail3] using (previousFrame p3 p4 proofBytes tail4 p4Eq p4Frame)
  have p2Frame : p2 ++ tail2 = frame := by
    simpa [tail2] using (previousFrame p2 p3 anchorBytes tail3 p3Eq p3Frame)
  have p1Frame : p1 ++ tail1 = frame := by
    simpa [tail1] using (previousFrame p1 p2 balanceBytes tail2 p2Eq p2Frame)
  let c0 : Cursor := { bytes := frame, position := leading.size, limit := frame.size }
  let c1 : Cursor := { bytes := frame, position := p1.size, limit := frame.size }
  let c2 : Cursor := { bytes := frame, position := p2.size, limit := frame.size }
  let c3 : Cursor := { bytes := frame, position := p3.size, limit := frame.size }
  let c4 : Cursor := { bytes := frame, position := p4.size, limit := frame.size }
  let c5 : Cursor := { bytes := frame, position := p5.size, limit := frame.size }
  have flagsBound : flags.toNat < 256 ^ 1 := by
    simpa using UInt8.toNat_lt flags
  have flagsSpec : FlagsWireSpec c0 flags c1 := by
    refine ⟨flags.toNat, ?_, by simp⟩
    simpa [c0, c1, p1] using
      (le_spec_in_frame leading tail1 frame 1 flags.toNat flagsBound (by simpa [p1] using p1Frame))
  have balanceSpec : I64Spec c1 balance c2 := by
    simpa [c1, c2, p2] using
      (i64_spec_in_frame p1 tail2 frame balance balanceBound (by simpa [p2] using p2Frame))
  have anchorSpec : Hash32WireSpec c2 anchor c3 := by
    simpa [c2, c3, p3] using hash32_spec_in_frame p2 tail3 frame anchor p3Frame
  obtain ⟨proofSpan, proofSpec, proofExtract⟩ :=
    varbytes_spec_in_frame p3 proof tail4 frame proofBound (by simpa [p4] using p4Frame)
  have proofSpec' : VarBytesSpec c3 proofSpan c4 := by
    simpa [c3, c4, p4] using proofSpec
  rcases proofSpec' with ⟨proofLength, afterProofLength, proofLengthSpec, proofBytesSpec⟩
  have proofLengthSource : CompactSize64Spec c3 proofSpan.length afterProofLength := by
    rw [bytesSpec_length proofBytesSpec]
    exact proofLengthSpec
  have proofBytesSource : BytesSpec proofSpan.length afterProofLength proofSpan c4 := by
    rw [bytesSpec_length proofBytesSpec]
    exact proofBytesSpec
  have actionSigValueSteps0 :=
    appendElements_steps_spec_of_mem SignatureValueWireSpec
      (fun destination signature => destination.fastAppend signature) (fun signature => signature)
      fastAppend_element_spec p4 tail5 actionSigs
      (fun before after signature member =>
        signature_value_spec_with_suffix before after signature (listAll_member actionSigWidths member))
  have actionSigValueSteps : Steps SignatureValueWireSpec actionCount
      { bytes := frame, position := p4.size, limit := frame.size } actionSigs
      { bytes := frame, position := p5.size, limit := frame.size } := by
    rw [← actionSigCount, ← p5Frame]
    simpa only [tail5, p5Eq, ByteArray.append_assoc] using actionSigValueSteps0
  obtain ⟨actionSigViews, actionSigViewSteps, actionSigsEq⟩ :=
    signatureSteps_views actionSigValueSteps
  have actionSigViewSteps' : Steps (fun first span last => BytesSpec actionSigBytes first span last)
      actionCount c4 actionSigViews c5 := by
    simpa [c4, c5] using actionSigViewSteps
  have bindingSpec := bytes_spec_in_frame p5 bindingSig suffix frame p6Frame
  have bindingSpec' : BytesSpec bindingSigBytes c5 { start := p5.size, stop := p6.size }
      { bytes := frame, position := p6.size, limit := frame.size } := by
    simpa [c5, p6, appendBytes, ByteArray.fastAppend_eq, bindingSigWidth, bindingSigBytes] using
      bindingSpec
  let view : View :=
    { span := { start := leading.size, stop := p6.size }
      flags
      flagsSpan := { start := leading.size, stop := p1.size }
      balance
      balanceSpan := { start := p1.size, stop := p2.size }
      anchor
      anchorSpan := { start := p2.size, stop := p3.size }
      proofLengthSpan := { start := p3.size, stop := afterProofLength.position }
      proof := proofSpan
      actionSigs := actionSigViews
      bindingSig := { start := p5.size, stop := p6.size } }
  have encodedSize : (append leading value).size =
      leading.size + (append ByteArray.empty value).size := by
    rw [append_prefix]
    simp [ByteArray.size_append]
  have nextPosition : p6.size = leading.size + (append ByteArray.empty value).size := by
    rw [p6Append, encodedSize]
  have specified : ViewWireSpec actionCount c0 view
      { bytes := frame, position := p6.size, limit := frame.size } := by
    refine ⟨rfl, rfl, c1, c2, c3, afterProofLength, c4, c5, flagsSpec, rfl, rfl, balanceSpec,
      rfl, rfl, anchorSpec, rfl, rfl, proofLengthSource, rfl, rfl, proofBytesSource,
      actionSigViewSteps', bindingSpec'⟩
  have bindingFrame : frame = p5 ++ (bindingSig ++ suffix) := by
    calc
      frame = p5 ++ tail5 := p5Frame.symm
      _ = p5 ++ (bindingSig ++ suffix) := rfl
  have bindingExtract :
      ({ start := p5.size, stop := p6.size } : Span).extract frame = bindingSig := by
    rw [bindingFrame]
    simpa [p6Eq] using span_extract_appended p5 bindingSig suffix
  refine ⟨view, ?_, ?_⟩
  · rw [← frameContract]
    simpa only [c0, nextPosition] using specified
  · rw [← frameContract]
    unfold View.materialize
    rw [proofExtract, bindingExtract]
    dsimp [view]
    rw [show actionSigViews.map (·.extract frame) = actionSigs by
      simpa [c4] using actionSigsEq]

end Tail

/-- Every representation-valid Orchard value has an independently specified
source witness for its writer interval, excluding arbitrary leading and suffix
bytes. -/
theorem wireSpec_append_with_suffix (leading suffix : ByteArray) (value : Value)
    (valid : value.WellFormed) :
    let written := append leading value
    let bytes := written ++ suffix
    WireSpec ⟨bytes, leading.size, bytes.size⟩ value ⟨bytes, written.size, bytes.size⟩ := by
  rcases value with ⟨actions, tail⟩
  rcases valid with ⟨actionsBound, actionDomain, tailDomain⟩
  cases actions with
  | nil =>
      cases tail with
      | none =>
          let afterActions := appendCounted leading Action.append []
          let bytes := afterActions ++ suffix
          have actionSource : CountedSpec Action.WireSpec
              ⟨bytes, leading.size, bytes.size⟩ []
              ⟨bytes, afterActions.size, bytes.size⟩ := by
            simpa [afterActions, bytes] using
              (appendCounted_spec_with_suffix_of_mem Action.WireSpec Action.append
                (fun action => Action.append ByteArray.empty action) Action.append_prefix
                leading [] suffix (fun _ _ _ member => by simp at member) actionsBound)
          obtain ⟨actionViews, actionViewsSource, actionViewsEq⟩ := Action.counted_views actionSource
          have actionViewsNil : actionViews = [] := List.map_eq_nil_iff.mp actionViewsEq
          subst actionViews
          let view : View :=
            { span := { start := leading.size, stop := afterActions.size }
              actions := []
              tail := none }
          have specified : ViewWireSpec
              ⟨bytes, leading.size, bytes.size⟩ view
              ⟨bytes, afterActions.size, bytes.size⟩ := by
            exact ⟨rfl, rfl, ⟨bytes, afterActions.size, bytes.size⟩, actionViewsSource, rfl⟩
          refine ⟨view, ?_, ?_⟩
          · simpa [afterActions, bytes, append] using specified
          · rfl
      | some present => simp at tailDomain
  | cons first rest =>
      cases tail with
      | none => simp at tailDomain
      | some tail =>
          have tailWellFormed : tail.WellFormed (first :: rest).length := by
            simpa using tailDomain
          let afterActions := appendCounted leading Action.append (first :: rest)
          let written := Tail.append afterActions tail
          let bytes := written ++ suffix
          let tailSuffix := Tail.append ByteArray.empty tail ++ suffix
          have atActions : bytes = afterActions ++ tailSuffix := by
            dsimp [bytes, written, tailSuffix]
            rw [Tail.append_prefix afterActions tail, ByteArray.append_assoc]
          have actionSource : CountedSpec Action.WireSpec
              ⟨bytes, leading.size, bytes.size⟩ (first :: rest)
              ⟨bytes, afterActions.size, bytes.size⟩ := by
            rw [atActions]
            exact appendCounted_spec_with_suffix_of_mem Action.WireSpec Action.append
              (fun action => Action.append ByteArray.empty action) Action.append_prefix
              leading (first :: rest) tailSuffix
              (fun before after action member =>
                Action.append_value_spec_with_suffix before after action
                  (listAll_member actionDomain member))
              actionsBound
          obtain ⟨actionViews, actionViewsSource, actionViewsEq⟩ := Action.counted_views actionSource
          have tailFrame : bytes = afterActions ++ Tail.append ByteArray.empty tail ++ suffix := by
            rw [atActions]
            exact ByteArray.append_assoc.symm
          have tailEndpoint : written.size =
              afterActions.size + (Tail.append ByteArray.empty tail).size := by
            dsimp [written]
            rw [Tail.append_prefix afterActions tail, ByteArray.size_append]
          obtain ⟨tailView, tailSource, tailEq⟩ :=
            Tail.append_value_spec_with_suffix afterActions suffix (first :: rest).length tail tailWellFormed
          rw [← tailFrame, ← tailEndpoint] at tailSource
          rw [← tailFrame] at tailEq
          cases actionViews with
          | nil => simp at actionViewsEq
          | cons action actionViews =>
              have actionViewsLength : (action :: actionViews).length = (first :: rest).length := by
                simpa only [List.length_map] using congrArg List.length actionViewsEq
              have tailSource' : Tail.ViewWireSpec (action :: actionViews).length
                  ⟨bytes, afterActions.size, bytes.size⟩ tailView
                  ⟨bytes, written.size, bytes.size⟩ := by
                rw [actionViewsLength]
                exact tailSource
              let view : View :=
                { span := { start := leading.size, stop := written.size }
                  actions := action :: actionViews
                  tail := some tailView }
              have specified : ViewWireSpec
                  ⟨bytes, leading.size, bytes.size⟩ view
                  ⟨bytes, written.size, bytes.size⟩ := by
                exact ⟨rfl, rfl, ⟨bytes, afterActions.size, bytes.size⟩, actionViewsSource, tailSource'⟩
              refine ⟨view, ?_, ?_⟩
              · simpa [afterActions, written, bytes, append] using specified
              · change
                  (⟨(action :: actionViews).map (Action.View.materialize bytes),
                    some (Tail.View.materialize bytes tailView)⟩ : Value) =
                    ⟨first :: rest, some tail⟩
                rw [actionViewsEq, tailEq]

/-- The source-level Orchard proof length is the exact opaque aggregate-proof
payload span and is never derived from the action count. -/
theorem ViewWireSpec.proofLength_eq_tail_span {cursor : Cursor} {view : View} {next : Cursor}
    (_source : ViewWireSpec cursor view next) :
    view.proofLength = (view.tail.map (fun tail => tail.proof.length)).getD 0 := rfl

/-- The empty raw Orchard region has no tail proof payload. -/
theorem ViewWireSpec.empty_proofLength {cursor : Cursor} {view : View} {next : Cursor}
    (source : ViewWireSpec cursor view next) (empty : view.actions = []) : view.proofLength = 0 := by
  cases view with
  | mk span actions tail =>
    cases actions with
    | nil =>
      cases tail <;> simp_all [View.proofLength, ViewWireSpec]
    | cons action rest => simp at empty

end Zcash.Pools.Orchard.WireV5
