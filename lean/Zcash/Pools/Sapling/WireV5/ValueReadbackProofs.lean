module
import all Zcash.Pools.Sapling.WireV5.Exec

public import Zcash.Pools.Sapling.WireV5.Proofs

@[expose] public section

namespace Zcash.Pools.Sapling.WireV5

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

private theorem replayHash32 {start cursor next : Cursor} {out : ByteArray} {hash : Hash32}
    (replay : AppendReplay start cursor out) (source : Hash32WireSpec cursor hash next) :
    AppendReplay start next (hash.appendWireBytes out) := by
  have original := Hash32WireSpec.source_extract_eq_appendLE source
  obtain ⟨_, le, _⟩ := source
  exact replay.fixed le.1 (appendLE_prefix out 32 hash.toNat) original

private theorem replayOpaque {start cursor next : Cursor} {out : ByteArray} {span : Span} {width : Nat}
    (replay : AppendReplay start cursor out) (source : BytesSpec width cursor span next) :
    AppendReplay start next (out.fastAppend (span.extract start.bytes)) := by
  apply replay.fixed source.1 (ByteArray.fastAppend_eq ..)
  rw [replay.sameBytes] at ⊢
  exact (replay.sameBytes ▸ bytesSpec_extract source).symm

private theorem replayI64 {start cursor next : Cursor} {out : ByteArray} {value : Int}
    (replay : AppendReplay start cursor out) (source : I64Spec cursor value next) :
    AppendReplay start next (appendI64 out value) := by
  exact replay.fixed source.1 (appendI64_prefix out value) (appendI64_extract_of_spec source)

private theorem fixedMinimum (width : Nat) :
    ElementMinimum width (fun cursor span next => BytesSpec width cursor span next) := by
  intro cursor span next source
  exact source.1.advances

private theorem replayOpaqueSteps {start cursor next : Cursor} {out : ByteArray} {width count : Nat}
    {spans : List Span} (replay : AppendReplay start cursor out)
    (steps : Steps (fun cursor span next => BytesSpec width cursor span next) count cursor spans next) :
    AppendReplay start next
      (appendElements appendBytes out (spans.map (fun span => span.extract start.bytes))) := by
  induction steps generalizing out with
  | nil => simpa [appendElements] using replay
  | cons source rest ih =>
      simpa [appendElements, appendBytes] using ih (replayOpaque replay source)

private theorem steps_materialized_sized {width count : Nat} {cursor next : Cursor}
    {spans : List Span}
    (steps : Steps (fun cursor span next => BytesSpec width cursor span next) count cursor spans next) :
    Sized width (spans.map (fun span => span.extract cursor.bytes)) := by
  unfold Sized All
  intro bytes member
  rcases List.mem_map.mp member with ⟨span, spanMember, rfl⟩
  obtain ⟨start, stop, source, sourceBytes, _, _, _⟩ :=
    steps_member_range (fixedMinimum width) steps span spanMember
  have valid := bytesSpec_span_valid source
  rw [sourceBytes] at valid
  rw [Span.extract_size valid]
  exact bytesSpec_length source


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

private theorem appendFixed_views_with_suffix (leading suffix : ByteArray) (width : Nat)
    (values : List ByteArray) (sized : Sized width values) :
    ∃ spans,
      Steps (BytesSpec width) values.length
        { bytes := leading ++ appendElements appendBytes ByteArray.empty values ++ suffix
          position := leading.size
          limit := (leading ++ appendElements appendBytes ByteArray.empty values ++ suffix).size }
        spans
        { bytes := leading ++ appendElements appendBytes ByteArray.empty values ++ suffix
          position := (leading ++ appendElements appendBytes ByteArray.empty values).size
          limit := (leading ++ appendElements appendBytes ByteArray.empty values ++ suffix).size } ∧
        spans.map (fun span =>
          span.extract (leading ++ appendElements appendBytes ByteArray.empty values ++ suffix)) = values := by
  induction values generalizing leading with
  | nil =>
      refine ⟨[], ?_, rfl⟩
      simpa [appendElements] using
        (Steps.nil { bytes := leading ++ suffix, position := leading.size, limit := (leading ++ suffix).size })
  | cons value values induction =>
      have valueSized : value.size = width := sized value (by simp)
      have restSized : Sized width values := by
        intro item member
        exact sized item (by simp [member])
      obtain ⟨restSpans, restSteps, restExtract⟩ :=
        induction (leading := appendBytes leading value) restSized
      have sequence :
          appendElements appendBytes ByteArray.empty (value :: values) =
            value ++ appendElements appendBytes ByteArray.empty values := by
        calc
          appendElements appendBytes ByteArray.empty (value :: values) =
              appendElements appendBytes (appendBytes ByteArray.empty value) values := rfl
          _ = appendBytes ByteArray.empty value ++
              appendElements appendBytes ByteArray.empty values :=
            appendElements_prefix appendBytes (fun bytes => appendBytes ByteArray.empty bytes)
              appendBytes_prefix (appendBytes ByteArray.empty value) values
          _ = value ++ appendElements appendBytes ByteArray.empty values := by
            simp [appendBytes, ByteArray.fastAppend_eq]
      let frame := leading ++ appendElements appendBytes ByteArray.empty (value :: values) ++ suffix
      have frameEq :
          appendBytes leading value ++ appendElements appendBytes ByteArray.empty values ++ suffix = frame := by
        simp [frame, sequence, appendBytes, ByteArray.fastAppend_eq, ByteArray.append_assoc]
      have headFrame :
          appendBytes leading value ++
              (appendElements appendBytes ByteArray.empty values ++ suffix) = frame := by
        rw [← ByteArray.append_assoc]
        exact frameEq
      have head := bytes_spec_in_frame leading value
        (appendElements appendBytes ByteArray.empty values ++ suffix) frame headFrame
      have head' : BytesSpec width
          { bytes := frame, position := leading.size, limit := frame.size }
          { start := leading.size, stop := (appendBytes leading value).size }
          { bytes := frame, position := (appendBytes leading value).size, limit := frame.size } := by
        simpa [valueSized] using head
      rw [frameEq] at restSteps restExtract
      have headExtract :
          ({ start := leading.size, stop := (appendBytes leading value).size } : Span).extract frame =
            value := by
        rw [← headFrame]
        simpa [appendBytes, ByteArray.fastAppend_eq, ByteArray.append_assoc] using
          span_extract_appended leading value
            (appendElements appendBytes ByteArray.empty values ++ suffix)
      refine ⟨{ start := leading.size, stop := (appendBytes leading value).size } :: restSpans, ?_, ?_⟩
      · simpa [frame, sequence, appendBytes, ByteArray.fastAppend_eq, ByteArray.size_append,
          Nat.add_assoc] using Steps.cons head' restSteps
      · change
          ({ start := leading.size, stop := (appendBytes leading value).size } : Span).extract frame ::
            restSpans.map (fun span => span.extract frame) = value :: values
        simp only [headExtract, restExtract]

private theorem appendFixed_prefix (out : ByteArray) (values : List ByteArray) :
    appendElements appendBytes out values =
      out ++ appendElements appendBytes ByteArray.empty values :=
  appendElements_prefix appendBytes (fun bytes => appendBytes ByteArray.empty bytes)
    appendBytes_prefix out values

namespace Spend

/-- Re-encoding a zero-copy V5 spend effect recovers exactly its consumed source bytes. -/
theorem ViewWireSpec.append_reconstruct {cursor next : Cursor} {view : View}
    (source : ViewWireSpec cursor view next) :
    append ByteArray.empty (View.materialize cursor.bytes view) =
      cursor.bytes.extract cursor.position next.position := by
  obtain ⟨_, _, _, _, cv, nullifier, rk⟩ := source
  have scalars := replayHash32 (replayHash32
    (replayHash32 (AppendReplay.initial cursor) cv) nullifier) rk
  exact scalars.original

/-- A fixed V5 spend writer has an independent source witness in any enclosing frame. -/
theorem append_value_spec_with_suffix (leading suffix : ByteArray) (value : Value)
    (_ : value.WellFormed) :
    WireSpec
      { bytes := leading ++ append ByteArray.empty value ++ suffix
        position := leading.size
        limit := (leading ++ append ByteArray.empty value ++ suffix).size }
      value
      { bytes := leading ++ append ByteArray.empty value ++ suffix
        position := leading.size + (append ByteArray.empty value).size
        limit := (leading ++ append ByteArray.empty value ++ suffix).size } := by
  rcases value with ⟨cv, nullifier, rk⟩
  let value : Value := ⟨cv, nullifier, rk⟩
  let p1 := cv.appendWireBytes leading
  let p2 := nullifier.appendWireBytes p1
  let p3 := rk.appendWireBytes p2
  let frame := p3 ++ suffix
  let cvBytes := cv.appendWireBytes ByteArray.empty
  let nullifierBytes := nullifier.appendWireBytes ByteArray.empty
  let tail2 := rk.appendWireBytes ByteArray.empty ++ suffix
  let tail1 := nullifierBytes ++ tail2
  have p3Append : p3 = append leading value := by rfl
  have frameContract : frame = leading ++ append ByteArray.empty value ++ suffix := by
    change p3 ++ suffix = leading ++ append ByteArray.empty value ++ suffix
    rw [p3Append, append_prefix]
  have p2Eq : p2 = p1 ++ nullifierBytes := by
    simpa [p2, nullifierBytes, Hash32.appendWireBytes] using appendLE_prefix p1 32 nullifier.toNat
  have p3Eq : p3 = p2 ++ rk.appendWireBytes ByteArray.empty := by
    simpa [p3, Hash32.appendWireBytes] using appendLE_prefix p2 32 rk.toNat
  have previousFrame (before after piece rest : ByteArray)
      (afterEq : after = before ++ piece) (afterFrame : after ++ rest = frame) :
      before ++ (piece ++ rest) = frame := by
    rw [← ByteArray.append_assoc, ← afterEq, afterFrame]
  have p3Frame : p3 ++ suffix = frame := rfl
  have p2Frame : p2 ++ tail2 = frame := by
    simpa [tail2] using (previousFrame p2 p3 (rk.appendWireBytes ByteArray.empty) suffix p3Eq p3Frame)
  have p1Frame : p1 ++ tail1 = frame := by
    simpa [tail1] using (previousFrame p1 p2 nullifierBytes tail2 p2Eq p2Frame)
  let c0 : Cursor := { bytes := frame, position := leading.size, limit := frame.size }
  let c1 : Cursor := { bytes := frame, position := p1.size, limit := frame.size }
  let c2 : Cursor := { bytes := frame, position := p2.size, limit := frame.size }
  have cvSpec := hash32_spec_in_frame leading tail1 frame cv p1Frame
  have nullifierSpec := hash32_spec_in_frame p1 tail2 frame nullifier p2Frame
  have rkSpec := hash32_spec_in_frame p2 suffix frame rk p3Frame
  let view : View := { span := { start := leading.size, stop := p3.size }, cv, nullifier, rk }
  have p3Position : p3.size = leading.size + 96 := by
    simp [p3, p2, p1, Hash32.appendWireBytes, appendLE_size]
  have encodedSize : (append leading value).size =
      leading.size + (append ByteArray.empty value).size := by
    rw [append_prefix]
    simp [ByteArray.size_append]
  have nextPosition : p3.size = leading.size + (append ByteArray.empty value).size := by
    rw [p3Append, encodedSize]
  have specified : ViewWireSpec c0 view { bytes := frame, position := p3.size, limit := frame.size } := by
    refine ⟨rfl, rfl, c1, c2, cvSpec, nullifierSpec, rkSpec⟩
  refine ⟨view, ?_, rfl⟩
  rw [← frameContract]
  simpa only [c0, nextPosition] using specified

end Spend

namespace Output

/-- All V5 output ciphertext spans lie in the specified source backing array. -/
theorem ViewWireSpec.ciphertext_spans_valid {cursor : Cursor} {view : View} {next : Cursor}
    (source : ViewWireSpec cursor view next) :
    view.encCiphertextSpan.ValidFor cursor.bytes ∧ view.outCiphertextSpan.ValidFor cursor.bytes := by
  have consumed := source.consumes
  have offsets := source.fixedOffsets
  have endpoint := consumed.position_eq
  simp [wireBytes] at endpoint
  have sourceBound := consumed.2.2
  have sourceBytes := consumed.1.2
  constructor
  · constructor
    · rw [offsets.1, offsets.2.1]
      omega
    · rw [offsets.2.1]
      exact Nat.le_trans (by omega) sourceBytes
  · constructor
    · rw [offsets.2.2.1, offsets.2.2.2]
      omega
    · rw [offsets.2.2.2]
      exact Nat.le_trans sourceBound sourceBytes

/-- A specified V5 output materializes to fields of the writer's fixed widths. -/
theorem ViewWireSpec.materialize_wellFormed {cursor : Cursor} {view : View} {next : Cursor}
    (source : ViewWireSpec cursor view next) :
    (View.materialize cursor.bytes view).WellFormed := by
  have valid := source.ciphertext_spans_valid
  have offsets := source.fixedOffsets
  have endpoint := source.consumes.position_eq
  unfold Value.WellFormed View.materialize
  constructor
  · rw [Span.extract_size valid.1]
    unfold Span.length
    rw [offsets.1, offsets.2.1]
    simp [encCiphertextBytes]
  · rw [Span.extract_size valid.2]
    unfold Span.length
    rw [offsets.2.2.1, offsets.2.2.2, endpoint]
    simp [wireBytes, outCiphertextBytes]

/-- Re-encoding a zero-copy V5 output effect recovers exactly its consumed source bytes. -/
theorem ViewWireSpec.append_reconstruct {cursor next : Cursor} {view : View}
    (source : ViewWireSpec cursor view next) :
    append ByteArray.empty (View.materialize cursor.bytes view) =
      cursor.bytes.extract cursor.position next.position := by
  obtain ⟨_, _, _, _, _, _, cv, cmu, ephemeral, encCiphertext, outCiphertext⟩ := source
  have scalars := replayHash32 (replayHash32
    (replayHash32 (AppendReplay.initial cursor) cv) cmu) ephemeral
  have allBytes := replayOpaque (replayOpaque scalars encCiphertext) outCiphertext
  exact allBytes.original

/-- A fixed V5 output writer has an independent source witness in any enclosing frame. -/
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
  rcases value with ⟨cv, cmu, ephemeralKey, encCiphertext, outCiphertext⟩
  rcases wellFormed with ⟨encLength, outLength⟩
  let value : Value := ⟨cv, cmu, ephemeralKey, encCiphertext, outCiphertext⟩
  let p1 := cv.appendWireBytes leading
  let p2 := cmu.appendWireBytes p1
  let p3 := ephemeralKey.appendWireBytes p2
  let p4 := p3.fastAppend encCiphertext
  let p5 := p4.fastAppend outCiphertext
  let frame := p5 ++ suffix
  let cmuBytes := cmu.appendWireBytes ByteArray.empty
  let ephemeralBytes := ephemeralKey.appendWireBytes ByteArray.empty
  let tail4 := outCiphertext ++ suffix
  let tail3 := encCiphertext ++ tail4
  let tail2 := ephemeralBytes ++ tail3
  let tail1 := cmuBytes ++ tail2
  have p5Append : p5 = append leading value := by rfl
  have frameContract : frame = leading ++ append ByteArray.empty value ++ suffix := by
    change p5 ++ suffix = leading ++ append ByteArray.empty value ++ suffix
    rw [p5Append, append_prefix]
  have p2Eq : p2 = p1 ++ cmuBytes := by
    simpa [p2, cmuBytes, Hash32.appendWireBytes] using appendLE_prefix p1 32 cmu.toNat
  have p3Eq : p3 = p2 ++ ephemeralBytes := by
    simpa [p3, ephemeralBytes, Hash32.appendWireBytes] using appendLE_prefix p2 32 ephemeralKey.toNat
  have p4Eq : p4 = p3 ++ encCiphertext := by simp [p4, ByteArray.fastAppend_eq]
  have p5Eq : p5 = p4 ++ outCiphertext := by simp [p5, ByteArray.fastAppend_eq]
  have previousFrame (before after piece rest : ByteArray)
      (afterEq : after = before ++ piece) (afterFrame : after ++ rest = frame) :
      before ++ (piece ++ rest) = frame := by
    rw [← ByteArray.append_assoc, ← afterEq, afterFrame]
  have p5Frame : p5 ++ suffix = frame := rfl
  have p4Frame : p4 ++ tail4 = frame := by
    simpa [tail4] using (previousFrame p4 p5 outCiphertext suffix p5Eq p5Frame)
  have p3Frame : p3 ++ tail3 = frame := by
    simpa [tail3] using (previousFrame p3 p4 encCiphertext tail4 p4Eq p4Frame)
  have p2Frame : p2 ++ tail2 = frame := by
    simpa [tail2] using (previousFrame p2 p3 ephemeralBytes tail3 p3Eq p3Frame)
  have p1Frame : p1 ++ tail1 = frame := by
    simpa [tail1] using (previousFrame p1 p2 cmuBytes tail2 p2Eq p2Frame)
  let c0 : Cursor := { bytes := frame, position := leading.size, limit := frame.size }
  let c1 : Cursor := { bytes := frame, position := p1.size, limit := frame.size }
  let c2 : Cursor := { bytes := frame, position := p2.size, limit := frame.size }
  let c3 : Cursor := { bytes := frame, position := p3.size, limit := frame.size }
  let c4 : Cursor := { bytes := frame, position := p4.size, limit := frame.size }
  have cvSpec := hash32_spec_in_frame leading tail1 frame cv p1Frame
  have cmuSpec := hash32_spec_in_frame p1 tail2 frame cmu p2Frame
  have ephemeralSpec := hash32_spec_in_frame p2 tail3 frame ephemeralKey p3Frame
  have encSpec := bytes_spec_in_frame p3 encCiphertext tail4 frame p4Frame
  have outSpec := bytes_spec_in_frame p4 outCiphertext suffix frame p5Frame
  have encSpec' : BytesSpec encCiphertextBytes c3 { start := p3.size, stop := p4.size } c4 := by
    simpa [c3, c4, p4, appendBytes, ByteArray.fastAppend_eq, encLength, encCiphertextBytes] using encSpec
  have outSpec' : BytesSpec outCiphertextBytes c4 { start := p4.size, stop := p5.size }
      { bytes := frame, position := p5.size, limit := frame.size } := by
    simpa [c4, p5, appendBytes, ByteArray.fastAppend_eq, outLength, outCiphertextBytes] using outSpec
  let view : View :=
    { span := { start := leading.size, stop := p5.size }, cv, cmu, ephemeralKey }
  have p3Position : p3.size = leading.size + 96 := by
    simp [p3, p2, p1, Hash32.appendWireBytes, appendLE_size]
  have p4Position : p4.size = leading.size + 676 := by
    simp [p4, ByteArray.fastAppend_eq, ByteArray.size_append, p3Position, encLength, encCiphertextBytes]
  have p5Position : p5.size = leading.size + 756 := by
    simp [p5, ByteArray.fastAppend_eq, ByteArray.size_append, p4Position, outLength, outCiphertextBytes]
  have encSpanEq : view.encCiphertextSpan = { start := p3.size, stop := p4.size } := by
    simp [view, View.encCiphertextSpan, p3Position, p4Position]
  have outSpanEq : view.outCiphertextSpan = { start := p4.size, stop := p5.size } := by
    simp [view, View.outCiphertextSpan, p4Position, p5Position]
  have encodedSize : (append leading value).size =
      leading.size + (append ByteArray.empty value).size := by
    rw [append_prefix]
    simp [ByteArray.size_append]
  have nextPosition : p5.size = leading.size + (append ByteArray.empty value).size := by
    rw [p5Append, encodedSize]
  have specified : ViewWireSpec c0 view { bytes := frame, position := p5.size, limit := frame.size } := by
    refine ⟨rfl, rfl, c1, c2, c3, c4, cvSpec, cmuSpec, ephemeralSpec, ?_, ?_⟩
    · rw [encSpanEq]
      exact encSpec'
    · rw [outSpanEq]
      exact outSpec'
  have encFrame : frame = p3 ++ (encCiphertext ++ tail4) := by
    calc
      frame = p3 ++ tail3 := p3Frame.symm
      _ = p3 ++ (encCiphertext ++ tail4) := rfl
  have outFrame : frame = p4 ++ (outCiphertext ++ suffix) := by
    calc
      frame = p4 ++ tail4 := p4Frame.symm
      _ = p4 ++ (outCiphertext ++ suffix) := rfl
  have encExtract : ({ start := p3.size, stop := p4.size } : Span).extract frame = encCiphertext := by
    rw [encFrame]
    simpa [p4Eq] using span_extract_appended p3 encCiphertext tail4
  have outExtract : ({ start := p4.size, stop := p5.size } : Span).extract frame = outCiphertext := by
    rw [outFrame]
    simpa [p5Eq] using span_extract_appended p4 outCiphertext suffix
  refine ⟨view, ?_, ?_⟩
  · rw [← frameContract]
    simpa only [c0, nextPosition] using specified
  · rw [← frameContract]
    unfold View.materialize
    rw [encSpanEq, outSpanEq, encExtract, outExtract]

end Output

/-- Appending a V5 Sapling region preserves its supplied output prefix. -/
theorem append_prefix (out : ByteArray) (value : Value) :
    append out value = out ++ append ByteArray.empty value := by
  rcases value with ⟨spends, outputs, balance, anchor, spendProofs, spendAuthSigs, outputProofs,
    bindingSig⟩
  have fixedPrefix (base : ByteArray) (values : List ByteArray) :
      appendElements appendBytes base values =
        base ++ appendElements appendBytes ByteArray.empty values :=
    appendElements_prefix appendBytes (fun bytes => appendBytes ByteArray.empty bytes)
      appendBytes_prefix base values
  have authorizationPrefix (base : ByteArray) :
      appendElements appendBytes
          (appendElements appendBytes (appendElements appendBytes base spendProofs) spendAuthSigs)
          outputProofs =
        base ++ appendElements appendBytes
          (appendElements appendBytes
            (appendElements appendBytes ByteArray.empty spendProofs) spendAuthSigs)
          outputProofs := by
    rw [fixedPrefix (appendElements appendBytes
      (appendElements appendBytes base spendProofs) spendAuthSigs) outputProofs,
      fixedPrefix (appendElements appendBytes base spendProofs) spendAuthSigs,
      fixedPrefix base spendProofs,
      fixedPrefix (appendElements appendBytes
        (appendElements appendBytes ByteArray.empty spendProofs) spendAuthSigs) outputProofs,
      fixedPrefix (appendElements appendBytes ByteArray.empty spendProofs) spendAuthSigs,
      fixedPrefix ByteArray.empty spendProofs]
    simp [ByteArray.append_assoc]
  have spendPrefix :
      appendCounted out Spend.append spends =
        out ++ appendCounted ByteArray.empty Spend.append spends :=
    appendCounted_prefix Spend.append (fun value => Spend.append ByteArray.empty value)
      Spend.append_prefix out spends
  have outputPrefix (base : ByteArray) :
      appendCounted base Output.append outputs =
        base ++ appendCounted ByteArray.empty Output.append outputs :=
    appendCounted_prefix Output.append (fun value => Output.append ByteArray.empty value)
      Output.append_prefix base outputs
  have effectsPrefix :
      appendCounted (appendCounted out Spend.append spends) Output.append outputs =
        out ++ appendCounted
          (appendCounted ByteArray.empty Spend.append spends) Output.append outputs := by
    calc
      appendCounted (appendCounted out Spend.append spends) Output.append outputs =
          appendCounted out Spend.append spends ++
            appendCounted ByteArray.empty Output.append outputs := outputPrefix _
      _ = (out ++ appendCounted ByteArray.empty Spend.append spends) ++
            appendCounted ByteArray.empty Output.append outputs := by rw [spendPrefix]
      _ = out ++ (appendCounted ByteArray.empty Spend.append spends ++
            appendCounted ByteArray.empty Output.append outputs) := ByteArray.append_assoc
      _ = out ++ appendCounted
            (appendCounted ByteArray.empty Spend.append spends) Output.append outputs := by
          exact congrArg (fun tail => out ++ tail) (outputPrefix _).symm
  have hashPrefix (base : ByteArray) (hash : Hash32) :
      hash.appendWireBytes base = base ++ hash.appendWireBytes ByteArray.empty := by
    simpa [Hash32.appendWireBytes] using appendLE_prefix base 32 hash.toNat
  cases spends with
  | nil =>
      cases outputs with
      | nil => simpa [append] using effectsPrefix
      | cons output outputs =>
          cases balance with
          | none => simpa [append] using effectsPrefix
          | some balance =>
              cases bindingSig with
              | none => simpa [append] using effectsPrefix
              | some bindingSig =>
                  have framedBalance :
                      appendI64 (appendCounted (appendCounted out Spend.append []) Output.append
                        (output :: outputs)) balance =
                        out ++ appendI64
                          (appendCounted (appendCounted ByteArray.empty Spend.append []) Output.append
                            (output :: outputs)) balance := by
                    rw [effectsPrefix, appendI64_prefix, ByteArray.append_assoc]
                    exact congrArg (fun tail => out ++ tail) (appendI64_prefix _ _).symm
                  change
                    (appendElements appendBytes
                      (appendElements appendBytes
                        (appendElements appendBytes
                          (appendI64
                            (appendCounted (appendCounted out Spend.append []) Output.append
                              (output :: outputs))
                            balance)
                          spendProofs)
                        spendAuthSigs)
                      outputProofs).fastAppend bindingSig =
                    out ++
                      (appendElements appendBytes
                        (appendElements appendBytes
                          (appendElements appendBytes
                            (appendI64
                              (appendCounted
                                (appendCounted ByteArray.empty Spend.append []) Output.append
                                (output :: outputs))
                              balance)
                            spendProofs)
                          spendAuthSigs)
                        outputProofs).fastAppend bindingSig
                  rw [authorizationPrefix, framedBalance]
                  rw [ByteArray.fastAppend_eq]
                  simpa [ByteArray.append_assoc] using
                    congrArg (fun bytes => bytes ++ bindingSig) (authorizationPrefix _).symm
  | cons spend spends =>
      cases balance with
      | none => simpa [append] using effectsPrefix
      | some balance =>
          cases anchor with
          | none => simpa [append] using effectsPrefix
          | some anchor =>
              cases bindingSig with
              | none => simpa [append] using effectsPrefix
              | some bindingSig =>
                  have framedBalance :
                      appendI64
                        (appendCounted (appendCounted out Spend.append (spend :: spends)) Output.append
                          outputs)
                        balance =
                        out ++ appendI64
                          (appendCounted
                            (appendCounted ByteArray.empty Spend.append (spend :: spends)) Output.append
                            outputs)
                          balance := by
                    rw [effectsPrefix, appendI64_prefix, ByteArray.append_assoc]
                    exact congrArg (fun tail => out ++ tail) (appendI64_prefix _ _).symm
                  have framedAnchor :
                      anchor.appendWireBytes
                        (appendI64
                          (appendCounted
                            (appendCounted out Spend.append (spend :: spends)) Output.append outputs)
                          balance) =
                        out ++ anchor.appendWireBytes
                          (appendI64
                            (appendCounted
                              (appendCounted ByteArray.empty Spend.append (spend :: spends)) Output.append
                              outputs)
                            balance) := by
                    rw [hashPrefix, framedBalance, ByteArray.append_assoc]
                    exact congrArg (fun tail => out ++ tail) (hashPrefix _ _).symm
                  change
                    (appendElements appendBytes
                      (appendElements appendBytes
                        (appendElements appendBytes
                          (anchor.appendWireBytes
                            (appendI64
                              (appendCounted
                                (appendCounted out Spend.append (spend :: spends)) Output.append outputs)
                              balance))
                          spendProofs)
                        spendAuthSigs)
                      outputProofs).fastAppend bindingSig =
                    out ++
                      (appendElements appendBytes
                        (appendElements appendBytes
                          (appendElements appendBytes
                            (anchor.appendWireBytes
                              (appendI64
                                (appendCounted
                                  (appendCounted ByteArray.empty Spend.append (spend :: spends))
                                  Output.append outputs)
                                balance))
                            spendProofs)
                          spendAuthSigs)
                        outputProofs).fastAppend bindingSig
                  rw [authorizationPrefix, framedAnchor]
                  rw [ByteArray.fastAppend_eq]
                  simpa [ByteArray.append_assoc] using
                    congrArg (fun bytes => bytes ++ bindingSig) (authorizationPrefix _).symm

/-- Materializing a specified V5 Sapling region satisfies every writer-domain constraint. -/
theorem ViewWireSpec.materialize_wellFormed {cursor : Cursor} {view : View} {next : Cursor}
    (source : ViewWireSpec cursor view next) :
    (View.materialize cursor.bytes view).WellFormed := by
  rcases view with ⟨span, spendViews, outputViews, balance, anchor, spendProofs, spendAuthSigs,
    outputProofs, bindingSig⟩
  rcases source with ⟨spanStart, spanStop, afterSpends, afterOutputs, spends, outputs, tails⟩
  have afterSpendsBytes : afterSpends.bytes = cursor.bytes :=
    (spends.advances Spend.elementMinimum).2.1
  have afterOutputsBytes : afterOutputs.bytes = cursor.bytes :=
    (outputs.advances Output.elementMinimum).2.1.trans afterSpendsBytes
  have spendsWellFormed :
      All Spend.Value.WellFormed
        (spendViews.map (Spend.View.materialize cursor.bytes)) := by
    simp [All, Spend.Value.WellFormed]
  have outputsWellFormed :
      All Output.Value.WellFormed
        (outputViews.map (Output.View.materialize cursor.bytes)) := by
    unfold All
    intro output member
    rcases List.mem_map.mp member with ⟨sourceOutput, sourceMember, materializedEq⟩
    rcases outputs.member_range Output.elementMinimum sourceMember with
      ⟨sourceCursor, endpoint, sourceOutputSpec, sourceBytes, _, _, _⟩
    have sourceWellFormed := sourceOutputSpec.materialize_wellFormed
    rw [sourceBytes, afterSpendsBytes] at sourceWellFormed
    simpa [materializedEq] using sourceWellFormed
  have spendsBound :
      (spendViews.map (Spend.View.materialize cursor.bytes)).length ≤ maxCompactSize64 := by
    simpa using spends.length_bound
  have outputsBound :
      (outputViews.map (Output.View.materialize cursor.bytes)).length ≤ maxCompactSize64 := by
    simpa using outputs.length_bound
  cases spendViews with
  | nil =>
      cases outputViews with
      | nil =>
          rcases tails with ⟨balanceNone, anchorNone, spendProofsNil, spendAuthSigsNil,
            outputProofsNil, bindingSigNone, nextEq⟩
          change balance = none at balanceNone
          change anchor = none at anchorNone
          change spendProofs = [] at spendProofsNil
          change spendAuthSigs = [] at spendAuthSigsNil
          change outputProofs = [] at outputProofsNil
          change bindingSig = none at bindingSigNone
          subst balance
          subst anchor
          subst spendProofs
          subst spendAuthSigs
          subst outputProofs
          subst bindingSig
          simp [View.materialize, Value.WellFormed, All, Sized, OptionalSized]
      | cons output outputViews =>
          rcases tails with ⟨balanceValue, balanceSpan, afterBalance, balanceEq, balanceWire,
            balanceStart, balanceStop, anchorNone, authorizations⟩
          rcases authorizations with ⟨afterSpendProofs, afterSpendAuthSigs, afterOutputProofs,
            spendProofsLength, spendProofsSteps, spendAuthSigsLength, spendAuthSigsSteps,
            outputProofsLength, outputProofsSteps, signature, bindingEq, bindingWire⟩
          change balance = some (balanceValue, balanceSpan) at balanceEq
          change anchor = none at anchorNone
          change bindingSig = some signature at bindingEq
          subst balance
          subst anchor
          subst bindingSig
          have afterBalanceBytes : afterBalance.bytes = cursor.bytes :=
            balanceWire.1.bytes_eq.trans afterOutputsBytes
          have spendProofsSized := steps_materialized_sized spendProofsSteps
          rw [afterBalanceBytes] at spendProofsSized
          have afterSpendProofsBytes : afterSpendProofs.bytes = cursor.bytes :=
            (steps_preserve_view (fixedMinimum proofBytes) spendProofsSteps).1.trans
              afterBalanceBytes
          have spendAuthSigsSized := steps_materialized_sized spendAuthSigsSteps
          rw [afterSpendProofsBytes] at spendAuthSigsSized
          have afterSpendAuthSigsBytes : afterSpendAuthSigs.bytes = cursor.bytes :=
            (steps_preserve_view (fixedMinimum spendAuthSigBytes) spendAuthSigsSteps).1.trans
              afterSpendProofsBytes
          have outputProofsSized := steps_materialized_sized outputProofsSteps
          rw [afterSpendAuthSigsBytes] at outputProofsSized
          have afterOutputProofsBytes : afterOutputProofs.bytes = cursor.bytes :=
            (steps_preserve_view (fixedMinimum proofBytes) outputProofsSteps).1.trans
              afterSpendAuthSigsBytes
          have bindingSized : (signature.extract cursor.bytes).size = bindingSigBytes := by
            have valid := bytesSpec_span_valid bindingWire
            rw [afterOutputProofsBytes] at valid
            rw [Span.extract_size valid]
            exact bytesSpec_length bindingWire
          unfold Value.WellFormed View.materialize
          refine ⟨spendsWellFormed, outputsWellFormed, spendsBound, outputsBound, ?_, ?_, ?_,
            spendProofsSized, spendAuthSigsSized, outputProofsSized, ?_, ?_, ?_⟩
          · simpa only [List.length_map] using spendProofsLength
          · simpa only [List.length_map] using spendAuthSigsLength
          · simpa only [List.length_map] using outputProofsLength
          · simp [OptionalSized, bindingSized]
          · exact I64Spec_value_range balanceWire
          · simp
  | cons spend spendViews =>
      rcases tails with ⟨balanceValue, balanceSpan, afterBalance, balanceEq, balanceWire,
        balanceStart, balanceStop, anchorTail⟩
      rcases anchorTail with ⟨anchorValue, anchorSpan, afterAnchor, anchorEq, anchorWire,
        anchorStart, anchorStop, authorizations⟩
      rcases authorizations with ⟨afterSpendProofs, afterSpendAuthSigs, afterOutputProofs,
        spendProofsLength, spendProofsSteps, spendAuthSigsLength, spendAuthSigsSteps,
        outputProofsLength, outputProofsSteps, signature, bindingEq, bindingWire⟩
      change balance = some (balanceValue, balanceSpan) at balanceEq
      change anchor = some (anchorValue, anchorSpan) at anchorEq
      change bindingSig = some signature at bindingEq
      subst balance
      subst anchor
      subst bindingSig
      have afterBalanceBytes : afterBalance.bytes = cursor.bytes :=
        balanceWire.1.bytes_eq.trans afterOutputsBytes
      obtain ⟨anchorRaw, anchorLE, anchorRawEq⟩ := anchorWire
      have afterAnchorBytes : afterAnchor.bytes = cursor.bytes :=
        anchorLE.1.bytes_eq.trans afterBalanceBytes
      have spendProofsSized := steps_materialized_sized spendProofsSteps
      rw [afterAnchorBytes] at spendProofsSized
      have afterSpendProofsBytes : afterSpendProofs.bytes = cursor.bytes :=
        (steps_preserve_view (fixedMinimum proofBytes) spendProofsSteps).1.trans afterAnchorBytes
      have spendAuthSigsSized := steps_materialized_sized spendAuthSigsSteps
      rw [afterSpendProofsBytes] at spendAuthSigsSized
      have afterSpendAuthSigsBytes : afterSpendAuthSigs.bytes = cursor.bytes :=
        (steps_preserve_view (fixedMinimum spendAuthSigBytes) spendAuthSigsSteps).1.trans
          afterSpendProofsBytes
      have outputProofsSized := steps_materialized_sized outputProofsSteps
      rw [afterSpendAuthSigsBytes] at outputProofsSized
      have afterOutputProofsBytes : afterOutputProofs.bytes = cursor.bytes :=
        (steps_preserve_view (fixedMinimum proofBytes) outputProofsSteps).1.trans
          afterSpendAuthSigsBytes
      have bindingSized : (signature.extract cursor.bytes).size = bindingSigBytes := by
        have valid := bytesSpec_span_valid bindingWire
        rw [afterOutputProofsBytes] at valid
        rw [Span.extract_size valid]
        exact bytesSpec_length bindingWire
      unfold Value.WellFormed View.materialize
      refine ⟨spendsWellFormed, outputsWellFormed, spendsBound, outputsBound, ?_, ?_, ?_,
        spendProofsSized, spendAuthSigsSized, outputProofsSized, ?_, ?_, ?_⟩
      · simpa only [List.length_map] using spendProofsLength
      · simpa only [List.length_map] using spendAuthSigsLength
      · simpa only [List.length_map] using outputProofsLength
      · simp [OptionalSized, bindingSized]
      · exact I64Spec_value_range balanceWire
      · simp

private theorem replaySpends {start cursor next : Cursor} {out : ByteArray} {views : List Spend.View}
    (replay : AppendReplay start cursor out) (source : CountedSpec Spend.ViewWireSpec cursor views next) :
    AppendReplay start next
      (appendCounted out Spend.append (views.map (Spend.View.materialize start.bytes))) :=
  by
    refine replay.counted source Spend.elementMinimum Spend.View.materialize Spend.append
      Spend.append_prefix ?_
    intro c n view source
    exact source.append_reconstruct.symm

private theorem replayOutputs {start cursor next : Cursor} {out : ByteArray} {views : List Output.View}
    (replay : AppendReplay start cursor out) (source : CountedSpec Output.ViewWireSpec cursor views next) :
    AppendReplay start next
      (appendCounted out Output.append (views.map (Output.View.materialize start.bytes))) :=
  by
    refine replay.counted source Output.elementMinimum Output.View.materialize Output.append
      Output.append_prefix ?_
    intro c n view source
    exact source.append_reconstruct.symm

private theorem spend_counted_views_with_suffix (leading suffix : ByteArray) (values : List Spend.Value)
    (valid : All Spend.Value.WellFormed values) (bounded : values.length ≤ maxCompactSize64) :
    ∃ views,
      CountedSpec Spend.ViewWireSpec
        { bytes := appendCounted leading Spend.append values ++ suffix
          position := leading.size
          limit := (appendCounted leading Spend.append values ++ suffix).size }
        views
        { bytes := appendCounted leading Spend.append values ++ suffix
          position := (appendCounted leading Spend.append values).size
          limit := (appendCounted leading Spend.append values ++ suffix).size } ∧
        views.map (Spend.View.materialize (appendCounted leading Spend.append values ++ suffix)) = values := by
  have source : CountedSpec Spend.WireSpec
      { bytes := appendCounted leading Spend.append values ++ suffix
        position := leading.size
        limit := (appendCounted leading Spend.append values ++ suffix).size }
      values
      { bytes := appendCounted leading Spend.append values ++ suffix
        position := (appendCounted leading Spend.append values).size
        limit := (appendCounted leading Spend.append values ++ suffix).size } :=
    appendCounted_spec_with_suffix_of_mem Spend.WireSpec Spend.append
      (fun value => Spend.append ByteArray.empty value) Spend.append_prefix leading values suffix
      (fun before after value member =>
        Spend.append_value_spec_with_suffix before after value (valid value member))
      bounded
  exact CountedSpec.unmaterialize source Spend.View.materialize Spend.elementMinimum (fun source => source)

private theorem output_counted_views_with_suffix (leading suffix : ByteArray) (values : List Output.Value)
    (valid : All Output.Value.WellFormed values) (bounded : values.length ≤ maxCompactSize64) :
    ∃ views,
      CountedSpec Output.ViewWireSpec
        { bytes := appendCounted leading Output.append values ++ suffix
          position := leading.size
          limit := (appendCounted leading Output.append values ++ suffix).size }
        views
        { bytes := appendCounted leading Output.append values ++ suffix
          position := (appendCounted leading Output.append values).size
          limit := (appendCounted leading Output.append values ++ suffix).size } ∧
        views.map (Output.View.materialize (appendCounted leading Output.append values ++ suffix)) = values := by
  have source : CountedSpec Output.WireSpec
      { bytes := appendCounted leading Output.append values ++ suffix
        position := leading.size
        limit := (appendCounted leading Output.append values ++ suffix).size }
      values
      { bytes := appendCounted leading Output.append values ++ suffix
        position := (appendCounted leading Output.append values).size
        limit := (appendCounted leading Output.append values ++ suffix).size } :=
    appendCounted_spec_with_suffix_of_mem Output.WireSpec Output.append
      (fun value => Output.append ByteArray.empty value) Output.append_prefix leading values suffix
      (fun before after value member =>
        Output.append_value_spec_with_suffix before after value (valid value member))
      bounded
  exact CountedSpec.unmaterialize source Output.View.materialize Output.elementMinimum (fun source => source)
/-- Re-encoding a zero-copy V5 Sapling region recovers exactly its consumed source bytes. -/
theorem ViewWireSpec.append_reconstruct {cursor : Cursor} {view : View} {next : Cursor}
    (source : ViewWireSpec cursor view next) :
    append ByteArray.empty (View.materialize cursor.bytes view) =
      cursor.bytes.extract cursor.position next.position := by
  rcases view with ⟨span, spendViews, outputViews, balance, anchor, spendProofs, spendAuthSigs,
    outputProofs, bindingSig⟩
  rcases source with ⟨spanStart, spanStop, afterSpends, afterOutputs, spends, outputs, tails⟩
  have spendsReplay :
      AppendReplay cursor afterSpends
        (appendCounted ByteArray.empty Spend.append
          (spendViews.map (Spend.View.materialize cursor.bytes))) :=
    replaySpends (AppendReplay.initial cursor) spends
  have effectsReplay :
      AppendReplay cursor afterOutputs
        (appendCounted
          (appendCounted ByteArray.empty Spend.append
            (spendViews.map (Spend.View.materialize cursor.bytes)))
          Output.append
          (outputViews.map (Output.View.materialize cursor.bytes))) :=
    replayOutputs spendsReplay outputs
  cases spendViews with
  | nil =>
      cases outputViews with
      | nil =>
          rcases tails with ⟨balanceNone, anchorNone, spendProofsNil, spendAuthSigsNil,
            outputProofsNil, bindingSigNone, nextEq⟩
          change balance = none at balanceNone
          change anchor = none at anchorNone
          change spendProofs = [] at spendProofsNil
          change spendAuthSigs = [] at spendAuthSigsNil
          change outputProofs = [] at outputProofsNil
          change bindingSig = none at bindingSigNone
          change next = afterOutputs at nextEq
          subst balance
          subst anchor
          subst spendProofs
          subst spendAuthSigs
          subst outputProofs
          subst bindingSig
          subst next
          simpa [View.materialize, append] using effectsReplay.original
      | cons output outputViews =>
          rcases tails with ⟨balanceValue, balanceSpan, afterBalance, balanceEq, balanceWire,
            balanceStart, balanceStop, anchorNone, authorizations⟩
          rcases authorizations with ⟨afterSpendProofs, afterSpendAuthSigs, afterOutputProofs,
            spendProofsLength, spendProofsSteps, spendAuthSigsLength, spendAuthSigsSteps,
            outputProofsLength, outputProofsSteps, signature, bindingEq, bindingWire⟩
          change balance = some (balanceValue, balanceSpan) at balanceEq
          change anchor = none at anchorNone
          change bindingSig = some signature at bindingEq
          subst balance
          subst anchor
          subst bindingSig
          have balanceReplay := replayI64 effectsReplay balanceWire
          have spendProofsReplay := replayOpaqueSteps balanceReplay spendProofsSteps
          have spendAuthSigsReplay := replayOpaqueSteps spendProofsReplay spendAuthSigsSteps
          have outputProofsReplay := replayOpaqueSteps spendAuthSigsReplay outputProofsSteps
          have bindingReplay := replayOpaque outputProofsReplay bindingWire
          change
            (appendElements appendBytes
              (appendElements appendBytes
                (appendElements appendBytes
                  (appendI64
                    (appendCounted
                      (appendCounted ByteArray.empty Spend.append []) Output.append
                      ((output :: outputViews).map (Output.View.materialize cursor.bytes)))
                    balanceValue)
                  (spendProofs.map (fun span => span.extract cursor.bytes)))
                (spendAuthSigs.map (fun span => span.extract cursor.bytes)))
              (outputProofs.map (fun span => span.extract cursor.bytes))).fastAppend
                (signature.extract cursor.bytes) =
              cursor.bytes.extract cursor.position next.position
          exact bindingReplay.original
  | cons spend spendViews =>
      rcases tails with ⟨balanceValue, balanceSpan, afterBalance, balanceEq, balanceWire,
        balanceStart, balanceStop, anchorTail⟩
      rcases anchorTail with ⟨anchorValue, anchorSpan, afterAnchor, anchorEq, anchorWire,
        anchorStart, anchorStop, authorizations⟩
      rcases authorizations with ⟨afterSpendProofs, afterSpendAuthSigs, afterOutputProofs,
        spendProofsLength, spendProofsSteps, spendAuthSigsLength, spendAuthSigsSteps,
        outputProofsLength, outputProofsSteps, signature, bindingEq, bindingWire⟩
      change balance = some (balanceValue, balanceSpan) at balanceEq
      change anchor = some (anchorValue, anchorSpan) at anchorEq
      change bindingSig = some signature at bindingEq
      subst balance
      subst anchor
      subst bindingSig
      have balanceReplay := replayI64 effectsReplay balanceWire
      have anchorReplay := replayHash32 balanceReplay anchorWire
      have spendProofsReplay := replayOpaqueSteps anchorReplay spendProofsSteps
      have spendAuthSigsReplay := replayOpaqueSteps spendProofsReplay spendAuthSigsSteps
      have outputProofsReplay := replayOpaqueSteps spendAuthSigsReplay outputProofsSteps
      have bindingReplay := replayOpaque outputProofsReplay bindingWire
      change
        (appendElements appendBytes
          (appendElements appendBytes
            (appendElements appendBytes
              (anchorValue.appendWireBytes
                (appendI64
                  (appendCounted
                    (appendCounted ByteArray.empty Spend.append
                      ((spend :: spendViews).map (Spend.View.materialize cursor.bytes)))
                    Output.append
                    (outputViews.map (Output.View.materialize cursor.bytes)))
                  balanceValue))
              (spendProofs.map (fun span => span.extract cursor.bytes)))
            (spendAuthSigs.map (fun span => span.extract cursor.bytes)))
          (outputProofs.map (fun span => span.extract cursor.bytes))).fastAppend
            (signature.extract cursor.bytes) =
          cursor.bytes.extract cursor.position next.position
      exact bindingReplay.original

private def frameAt (bytes : ByteArray) (position : Nat) : Cursor :=
  ⟨bytes, position, bytes.size⟩

private theorem effects_source (leading suffix : ByteArray) (value : Value)
    (spendsValid : All Spend.Value.WellFormed value.spends)
    (outputsValid : All Output.Value.WellFormed value.outputs)
    (spendsBound : value.spends.length ≤ maxCompactSize64)
    (outputsBound : value.outputs.length ≤ maxCompactSize64) :
    let mid := appendCounted leading Spend.append value.spends
    let endEffects := appendCounted mid Output.append value.outputs
    let frame := endEffects ++ suffix
    ∃ spendViews outputViews,
      CountedSpec Spend.ViewWireSpec (frameAt frame leading.size) spendViews (frameAt frame mid.size) ∧
      CountedSpec Output.ViewWireSpec (frameAt frame mid.size) outputViews (frameAt frame endEffects.size) ∧
      spendViews.map (Spend.View.materialize frame) = value.spends ∧
      outputViews.map (Output.View.materialize frame) = value.outputs := by
  intro mid endEffects frame
  obtain ⟨outputViews, outs, outputEq⟩ :=
    output_counted_views_with_suffix mid suffix value.outputs outputsValid outputsBound
  let rest := appendCounted ByteArray.empty Output.append value.outputs ++ suffix
  have split : frame = mid ++ rest := by
    change appendCounted mid Output.append value.outputs ++ suffix = _
    rw [appendCounted_prefix _ _ Output.append_prefix, ByteArray.append_assoc]
  obtain ⟨spendViews, ins, spendEq⟩ :=
    spend_counted_views_with_suffix leading rest value.spends spendsValid spendsBound
  change CountedSpec Spend.ViewWireSpec (frameAt (mid ++ rest) leading.size) spendViews
    (frameAt (mid ++ rest) mid.size) at ins
  change spendViews.map (Spend.View.materialize (mid ++ rest)) = value.spends at spendEq
  rw [← split] at ins spendEq
  exact ⟨spendViews, outputViews, ins, outs, spendEq, outputEq⟩

private theorem fixed_source (leading suffix : ByteArray) (width : Nat)
    (values : List ByteArray) (sized : Sized width values) :
    let written := appendElements appendBytes leading values
    let frame := written ++ suffix
    ∃ views, Steps (BytesSpec width) values.length
        (frameAt frame leading.size) views (frameAt frame written.size) ∧
      views.map (·.extract frame) = values := by
  dsimp only
  rw [appendFixed_prefix leading values]
  exact appendFixed_views_with_suffix leading suffix width values sized

set_option maxHeartbeats 800000 in
private theorem active_source (leading suffix : ByteArray) (value : Value)
    (balance : Int) (binding : ByteArray)
    (valid : value.WellFormed) (active : value.spends ≠ [] ∨ value.outputs ≠ [])
    (balanceEq : value.balance = some balance) (sigEq : value.bindingSig = some binding)
    (anchorIff : value.spends = [] ↔ value.anchor = none) :
    let first := appendCounted leading Spend.append value.spends
    let effects := appendCounted first Output.append value.outputs
    let b := appendI64 effects balance
    let a := value.anchor.elim b (fun anchor => anchor.appendWireBytes b)
    let p := appendElements appendBytes a value.spendProofs
    let s := appendElements appendBytes p value.spendAuthSigs
    let o := appendElements appendBytes s value.outputProofs
    let written := o ++ binding
    let frame := written ++ suffix
    WireSpec (frameAt frame leading.size) value (frameAt frame written.size) := by
  intro first effects b a p s o written frame
  obtain ⟨vsp, vout, nsp, nout, np, ns, no, wp, ws, wo, wb, vb, _⟩ := valid
  rw [sigEq] at wb
  rw [balanceEq] at vb
  change binding.size = bindingSigBytes at wb
  change I64InRange balance at vb
  let tail := Option.elim value.anchor (appendI64 ByteArray.empty balance)
    (fun anchor => (appendI64 ByteArray.empty balance) ++ anchor.toWireBytes)
  let os := binding ++ suffix
  let ss := appendElements appendBytes ByteArray.empty value.outputProofs ++ os
  let ps := appendElements appendBytes ByteArray.empty value.spendAuthSigs ++ ss
  let xs := appendElements appendBytes ByteArray.empty value.spendProofs ++ ps
  have atO : frame = o ++ os := ByteArray.append_assoc
  have atS : frame = s ++ ss := by rw [atO]; simp only [o, ss, appendFixed_prefix s, ByteArray.append_assoc]
  have atP : frame = p ++ ps := by rw [atS]; simp only [s, ps, appendFixed_prefix p, ByteArray.append_assoc]
  have atA : frame = a ++ xs := by rw [atP]; simp only [p, xs, appendFixed_prefix a, ByteArray.append_assoc]
  have atE : frame = effects ++ (tail ++ xs) := by
    rw [atA]
    have balancePrefix : b = effects ++ appendI64 ByteArray.empty balance := by
      change appendI64 effects balance = _
      unfold appendI64
      exact appendLE_prefix _ _ _
    cases h : value.anchor with
    | none => simp only [a, tail, h, Option.elim, balancePrefix, ByteArray.append_assoc]
    | some anchor =>
      simp only [a, tail, h, Option.elim, Hash32.appendWireBytes_eq, balancePrefix, ByteArray.append_assoc]
  let f := frameAt frame
  obtain ⟨spends, outputs, spendWire, outputWire, spendEq, outputEq⟩ :=
    effects_source leading (tail ++ xs) value vsp vout nsp nout
  rw [← atE] at spendWire outputWire spendEq outputEq
  have spLen : spends.length = value.spends.length := by simpa using congrArg List.length spendEq
  have outLen : outputs.length = value.outputs.length := by simpa using congrArg List.length outputEq
  obtain ⟨proofs, proofWire, proofEq⟩ := fixed_source a ps proofBytes value.spendProofs wp
  obtain ⟨signatures, sigWire, sigsEq⟩ := fixed_source p ss spendAuthSigBytes value.spendAuthSigs ws
  obtain ⟨outputProofs, outWire, outEq⟩ := fixed_source s os proofBytes value.outputProofs wo
  rw [← atP] at proofWire proofEq
  rw [← atS] at sigWire sigsEq
  rw [← atO] at outWire outEq
  let finalSig : Span := ⟨o.size, written.size⟩
  have bindingWire : BytesSpec bindingSigBytes (f o.size) finalSig (f written.size) := by
    have frames : appendBytes o binding ++ suffix = frame := by
      simp only [frame, written, appendBytes, ByteArray.fastAppend_eq]
    have source := bytes_spec_in_frame o binding suffix frame frames
    simpa only [f, frameAt, finalSig, written, appendBytes, ByteArray.fastAppend_eq, wb] using source
  have bindingBytes : finalSig.extract frame = binding := by
    rw [atO]
    exact span_extract_appended o binding suffix
  have anchorBytes (anchor : Hash32) (h : value.anchor = some anchor) :
      a = anchor.appendWireBytes b := by simp only [a, h, Option.elim]
  have anchorNone (h : value.anchor = none) : a = b := by simp only [a, h, Option.elim]
  let balanceSpan : Span := ⟨effects.size, b.size⟩
  let anchorSpan : Span := ⟨b.size, a.size⟩
  let view : View := ⟨⟨leading.size, written.size⟩, spends, outputs, some (balance, balanceSpan),
    value.anchor.map (·, anchorSpan), proofs, signatures, outputProofs, some finalSig⟩
  have auth : AuthorizationWireSpec spends.length outputs.length (f a.size) view (f written.size) := by
    have pLength : proofs.length = spends.length := by simpa [spLen, np] using congrArg List.length proofEq
    have sLength : signatures.length = spends.length := by simpa [spLen, ns] using congrArg List.length sigsEq
    have oLength : outputProofs.length = outputs.length := by simpa [outLen, no] using congrArg List.length outEq
    rw [np, ← spLen] at proofWire
    rw [ns, ← spLen] at sigWire
    rw [no, ← outLen] at outWire
    exact ⟨f p.size, f s.size, f o.size, pLength, proofWire, sLength, sigWire, oLength, outWire,
      finalSig, rfl, bindingWire⟩
  have balanceSource : I64Spec (f effects.size) balance (f b.size) := by
    have fromB : frame = b ++ (value.anchor.elim xs (fun anchor => anchor.toWireBytes ++ xs)) := by
      rw [atA]
      cases h : value.anchor <;> simp only [a, h, Option.elim, Hash32.appendWireBytes_eq, ByteArray.append_assoc]
    dsimp only [f, frameAt]
    rw [fromB]
    simpa only [b, ByteArray.size_append, appendI64_size] using
      appendI64_spec_with_suffix effects balance
        (value.anchor.elim xs (fun anchor => anchor.toWireBytes ++ xs)) vb
  have tailSource : ActiveTailWireSpec (f effects.size) view (f written.size) := by
    refine ⟨balance, balanceSpan, f b.size, rfl, balanceSource, rfl, rfl, ?_⟩
    change if spends = [] then _ else _
    by_cases empty : spends = []
    · have h : value.anchor = none := anchorIff.mp (List.map_eq_nil_iff.mpr empty ▸ spendEq.symm)
      rw [ite_eq_left empty]
      exact ⟨by simp [view, h], anchorNone h ▸ auth⟩
    · rw [ite_eq_right empty]
      cases h : value.anchor with
      | none =>
        have spendNil := anchorIff.mpr h
        rw [spendNil] at spendEq
        exact (empty (List.map_eq_nil_iff.mp spendEq)).elim
      | some anchor =>
        have frames : anchor.appendWireBytes b ++ xs = frame := by rw [atA, anchorBytes anchor h]
        have anchorWire := hash32_spec_in_frame b xs frame anchor frames
        refine ⟨anchor, anchorSpan, f a.size, by simp [view, h], ?_, rfl, rfl, auth⟩
        rw [anchorBytes anchor h]
        exact anchorWire
  refine ⟨view, ⟨rfl, rfl, f first.size, f effects.size, spendWire, outputWire, ?_⟩, ?_⟩
  · cases se : view.spends with
    | nil =>
      cases oe : view.outputs with
      | nil =>
        have spendsEmpty : spends = [] := se
        have outputsEmpty : outputs = [] := oe
        exfalso
        rcases active with sp | ou
        · exact sp (by simpa only [spendsEmpty, List.map_nil] using spendEq.symm)
        · exact ou (by simpa only [outputsEmpty, List.map_nil] using outputEq.symm)
      | cons => exact tailSource
    | cons => exact tailSource
  · have projectedAnchor : (value.anchor.map (·, anchorSpan)).map Prod.fst = value.anchor := by
      cases value.anchor <;> rfl
    change (⟨spends.map (Spend.View.materialize frame), outputs.map (Output.View.materialize frame),
      some balance, (value.anchor.map (·, anchorSpan)).map Prod.fst, proofs.map (·.extract frame),
      signatures.map (·.extract frame), outputProofs.map (·.extract frame),
      some (finalSig.extract frame)⟩ : Value) = value
    rw [spendEq, outputEq, proofEq, sigsEq, outEq, projectedAnchor, bindingBytes, ← balanceEq, ← sigEq]

/-- Every checked Sapling value has an independent source witness in its exact
appended interval even when there are bytes before and after the region. -/
theorem wireSpec_append_with_suffix (leading suffix : ByteArray) (value : Value)
    (valid : value.WellFormed) :
    let written := append leading value
    let bytes := written ++ suffix
    WireSpec ⟨bytes, leading.size, bytes.size⟩ value ⟨bytes, written.size, bytes.size⟩ := by
  rcases value with ⟨spends, outputs, balance, anchor, spendProofs, spendAuthSigs, outputProofs, binding⟩
  cases spends with
  | nil =>
    cases outputs with
    | nil =>
      obtain ⟨vsp, vout, nsp, nout, np, ns, no, _, _, _, _, _, balanceNil, anchorNil, bindingNil⟩ := valid
      change balance = none at balanceNil
      change anchor = none at anchorNil
      change binding = none at bindingNil
      have pNil : spendProofs = [] := List.length_eq_zero_iff.mp np
      have sNil : spendAuthSigs = [] := List.length_eq_zero_iff.mp ns
      have oNil : outputProofs = [] := List.length_eq_zero_iff.mp no
      subst balance anchor binding spendProofs spendAuthSigs outputProofs
      let value : Value := ⟨[], [], none, none, [], [], [], none⟩
      let first := appendCounted leading Spend.append []
      let written := appendCounted first Output.append []
      let bytes := written ++ suffix
      obtain ⟨sp, ou, sw, ow, se, oe⟩ := effects_source leading suffix value vsp vout nsp nout
      have spNil : sp = [] := List.map_eq_nil_iff.mp se
      have ouNil : ou = [] := List.map_eq_nil_iff.mp oe
      subst sp ou
      exact ⟨⟨⟨leading.size, written.size⟩, [], [], none, none, [], [], [], none⟩,
        ⟨rfl, rfl, frameAt bytes first.size, frameAt bytes written.size, sw, ow,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
    | cons output outputs =>
      have presence := valid.2.2.2.2.2.2.2.2.2.2.2.2
      change balance.isSome = true ∧ anchor = none ∧ binding.isSome = true at presence
      obtain ⟨balanceSome, rfl, bindingSome⟩ := presence
      cases balance with
      | none => simp at balanceSome
      | some balance =>
        cases binding with
        | none => simp at bindingSome
        | some binding =>
          let value : Value := ⟨[], output :: outputs, some balance, none, spendProofs,
            spendAuthSigs, outputProofs, some binding⟩
          let effects := appendCounted
            (appendCounted leading Spend.append value.spends) Output.append value.outputs
          let p := appendElements appendBytes (appendI64 effects balance) spendProofs
          let s := appendElements appendBytes p spendAuthSigs
          let o := appendElements appendBytes s outputProofs
          have written : append leading value = o ++ binding := by
            change o.fastAppend binding = _
            rw [ByteArray.fastAppend_eq]
          change WireSpec (frameAt (append leading value ++ suffix) leading.size) value
            (frameAt (append leading value ++ suffix) (append leading value).size)
          rw [written]
          exact active_source leading suffix value balance binding valid
            (.inr (by simp [value])) rfl rfl (by simp [value])
  | cons spend spends =>
    have presence := valid.2.2.2.2.2.2.2.2.2.2.2.2
    change balance.isSome = true ∧ anchor.isSome = true ∧ binding.isSome = true at presence
    obtain ⟨balanceSome, anchorSome, bindingSome⟩ := presence
    cases balance with
    | none => simp at balanceSome
    | some balance =>
      cases anchor with
      | none => simp at anchorSome
      | some anchor =>
        cases binding with
        | none => simp at bindingSome
        | some binding =>
          let value : Value := ⟨spend :: spends, outputs, some balance, some anchor, spendProofs,
            spendAuthSigs, outputProofs, some binding⟩
          let effects := appendCounted
            (appendCounted leading Spend.append value.spends) Output.append value.outputs
          let p := appendElements appendBytes (anchor.appendWireBytes (appendI64 effects balance)) spendProofs
          let s := appendElements appendBytes p spendAuthSigs
          let o := appendElements appendBytes s outputProofs
          have written : append leading value = o ++ binding := by
            change o.fastAppend binding = _
            rw [ByteArray.fastAppend_eq]
          change WireSpec (frameAt (append leading value ++ suffix) leading.size) value
            (frameAt (append leading value ++ suffix) (append leading value).size)
          rw [written]
          exact active_source leading suffix value balance binding valid
            (.inl (by simp [value])) rfl rfl (by simp [value])

end Zcash.Pools.Sapling.WireV5
