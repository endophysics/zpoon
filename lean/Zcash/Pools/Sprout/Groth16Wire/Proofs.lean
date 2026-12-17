module

public import Lean.Elab.Tactic.Omega
public import Zcash.Encoding.Fields.ReconstructionProofs
public import Zcash.Pools.Sprout.FieldsProofs
public import Zcash.Pools.Sprout.Groth16Wire.Exec

@[expose] public section

namespace Zcash.Pools.Sprout.Groth16Wire

open Zcash.Encoding.Fields
open Zcash.Encoding.Words
open Zcash.Types

attribute [local simp] bind pure Functor.map Except.bind Except.map Except.pure

/-- The independent Groth16 JoinSplit grammar consumes exactly 1,698 bytes. -/
theorem ViewWireSpec.consumes {cursor : Cursor} {view : View} {next : Cursor}
    (specified : ViewWireSpec cursor view next) : cursor.Consumes next wireBytes := by
  rcases specified with ⟨_, _, afterScalars, afterProof, afterCiphertext0, scalars,
    proof, ciphertext0, ciphertext1⟩
  have all := Cursor.Consumes.trans
    (Cursor.Consumes.trans (Cursor.Consumes.trans scalars.consumes proof.1) ciphertext0.1)
    ciphertext1.1
  simpa [wireBytes, scalarBytes, Zcash.Pools.Sprout.Fields.scalarBytes, proofBytes,
    ciphertextBytes] using all

/-- A raw Groth16 JoinSplit always advances by its full fixed width. -/
theorem elementMinimum : ElementMinimum wireBytes ViewWireSpec := by
  intro cursor view next specified
  have consumed := specified.consumes
  refine ⟨consumed.1, consumed.bytes_eq, consumed.limit_eq, ?_, consumed.2.2⟩
  rw [consumed.position_eq]
  omega

/-- Every source witness establishes the three protocol offsets. -/
theorem ViewWireSpec.fixedOffsets {cursor : Cursor} {view : View} {next : Cursor}
    (specified : ViewWireSpec cursor view next) :
    view.proofSpan.start = cursor.position + 304 ∧
    view.proofSpan.stop = cursor.position + 496 ∧
    view.firstCiphertextSpan.start = cursor.position + 496 ∧
    view.firstCiphertextSpan.stop = cursor.position + 1097 ∧
    view.secondCiphertextSpan.start = cursor.position + 1097 ∧
    view.secondCiphertextSpan.stop = next.position := by
  rcases specified with ⟨spanStart, spanStop, afterScalars, afterProof, afterCiphertext0,
    scalars, proof, ciphertext0, ciphertext1⟩
  have scalarPosition := scalars.consumes.position_eq
  have proofPosition := proof.1.position_eq
  have ciphertext0Position := ciphertext0.1.position_eq
  have ciphertext1Position := ciphertext1.1.position_eq
  unfold View.proofSpan View.firstCiphertextSpan View.secondCiphertextSpan
  simp [scalarBytes, Zcash.Pools.Sprout.Fields.scalarBytes, proofBytes, ciphertextBytes] at scalarPosition proofPosition ciphertext0Position ciphertext1Position ⊢
  omega

/-- The retained whole-record span has the exact Groth16 serialized width. -/
theorem ViewWireSpec.span_length {cursor : Cursor} {view : View} {next : Cursor}
    (specified : ViewWireSpec cursor view next) : view.span.length = wireBytes := by
  have consumed := specified.consumes
  unfold Span.length
  rw [specified.1, specified.2.1, consumed.position_eq]
  simp [wireBytes]

/-- The executable parser agrees with the independently stated Groth16 grammar. -/
theorem read_iff (cursor : Cursor) (view : View) (next : Cursor) :
    read cursor = .ok (view, next) ↔ ViewWireSpec cursor view next := by
  constructor
  · intro decoded
    by_cases available : wireBytes ≤ cursor.remaining
    · cases scalarDecoded : Zcash.Pools.Sprout.Fields.read cursor with
      | error error => simp [read, available, scalarDecoded] at decoded
      | ok scalarResult =>
        rcases scalarResult with ⟨scalars, afterScalars⟩
        cases proofDecoded : consume proofBytes afterScalars with
        | error error => simp [read, available, scalarDecoded, proofDecoded] at decoded
        | ok afterProof =>
          cases ciphertext0Decoded : consume ciphertextBytes afterProof with
          | error error => simp [read, available, scalarDecoded, proofDecoded,
              ciphertext0Decoded] at decoded
          | ok afterCiphertext0 =>
            cases ciphertext1Decoded : consume ciphertextBytes afterCiphertext0 with
            | error error => simp [read, available, scalarDecoded, proofDecoded,
                ciphertext0Decoded, ciphertext1Decoded] at decoded
            | ok afterCiphertext1 =>
              let parsed : View := ⟨scalars,
                { start := cursor.position, stop := afterCiphertext1.position }⟩
              have same : (parsed, afterCiphertext1) = (view, next) := by
                simpa [read, available, scalarDecoded, proofDecoded, ciphertext0Decoded,
                  ciphertext1Decoded, parsed] using decoded
              obtain ⟨viewEq, nextEq⟩ := Prod.mk.inj same
              subst view
              subst next
              have scalarSource :=
                (Zcash.Pools.Sprout.Fields.read_iff _ _ _).mp scalarDecoded
              have proofConsumes := (consume_iff _ _ _).mp proofDecoded
              have ciphertext0Consumes := (consume_iff _ _ _).mp ciphertext0Decoded
              have ciphertext1Consumes := (consume_iff _ _ _).mp ciphertext1Decoded
              have scalarPosition : afterScalars.position = cursor.position + 304 := by
                simpa [scalarBytes, Zcash.Pools.Sprout.Fields.scalarBytes] using
                  scalarSource.consumes.position_eq
              have proofPosition : afterProof.position = afterScalars.position + 192 := by
                simpa [proofBytes] using proofConsumes.position_eq
              have ciphertext0Position : afterCiphertext0.position = afterProof.position + 601 := by
                simpa [ciphertextBytes] using ciphertext0Consumes.position_eq
              have ciphertext1Position : afterCiphertext1.position =
                  afterCiphertext0.position + 601 := by
                simpa [ciphertextBytes] using ciphertext1Consumes.position_eq
              dsimp [parsed, View.proofSpan, View.firstCiphertextSpan,
                View.secondCiphertextSpan]
              exact ⟨rfl, rfl, afterScalars, afterProof, afterCiphertext0, scalarSource,
                ⟨proofConsumes, by
                  change cursor.position + scalarBytes = afterScalars.position
                  simpa [scalarBytes, Zcash.Pools.Sprout.Fields.scalarBytes] using
                    scalarPosition.symm, by
                  change cursor.position + scalarBytes + proofBytes = afterProof.position
                  simp only [scalarBytes, Zcash.Pools.Sprout.Fields.scalarBytes, proofBytes]
                  omega⟩,
                ⟨ciphertext0Consumes, by
                  change cursor.position + scalarBytes + proofBytes = afterProof.position
                  simp only [scalarBytes, Zcash.Pools.Sprout.Fields.scalarBytes, proofBytes]
                  omega, by
                  change cursor.position + scalarBytes + proofBytes + ciphertextBytes =
                    afterCiphertext0.position
                  simp only [scalarBytes, Zcash.Pools.Sprout.Fields.scalarBytes, proofBytes,
                    ciphertextBytes]
                  omega⟩,
                ⟨ciphertext1Consumes, by
                  change cursor.position + scalarBytes + proofBytes + ciphertextBytes =
                    afterCiphertext0.position
                  simp only [scalarBytes, Zcash.Pools.Sprout.Fields.scalarBytes, proofBytes,
                    ciphertextBytes]
                  omega, by
                  change cursor.position + scalarBytes + proofBytes + ciphertextBytes +
                    ciphertextBytes = afterCiphertext1.position
                  simp only [scalarBytes, Zcash.Pools.Sprout.Fields.scalarBytes, proofBytes,
                    ciphertextBytes]
                  omega⟩⟩
    · simp [read, available] at decoded
  · intro specified
    have consumed := specified.consumes
    have available : wireBytes ≤ cursor.remaining := by
      have fits := consumed.fits
      have endpoint := consumed.position_eq
      simp [wireBytes] at endpoint
      unfold Cursor.remaining
      omega
    rcases specified with ⟨spanStart, spanStop, afterScalars, afterProof, afterCiphertext0,
      scalars, proof, ciphertext0, ciphertext1⟩
    have scalarDecoded := (Zcash.Pools.Sprout.Fields.read_iff _ _ _).mpr scalars
    have proofDecoded := (consume_iff _ _ _).mpr proof.1
    have ciphertext0Decoded := (consume_iff _ _ _).mpr ciphertext0.1
    have ciphertext1Decoded := (consume_iff _ _ _).mpr ciphertext1.1
    cases view with
    | mk scalar span =>
      cases span with
      | mk start stop =>
        change start = cursor.position at spanStart
        change stop = next.position at spanStop
        subst start
        subst stop
        simp [read, available, scalarDecoded, proofDecoded, ciphertext0Decoded,
          ciphertext1Decoded]

/-- Exact framing accepts precisely a complete bounded Groth16 description. -/
theorem readExact_iff (cursor : Cursor) (view : View) :
    readExact cursor = .ok view ↔
      ViewWireSpec cursor view { cursor with position := cursor.limit } := by
  constructor
  · intro decoded
    cases parsed : read cursor with
    | error error => simp [readExact, parsed] at decoded
    | ok result =>
      rcases result with ⟨parsedView, next⟩
      by_cases exact : next.position = cursor.limit
      · have viewEq : parsedView = view := by simpa [readExact, parsed, exact] using decoded
        subst view
        have source := (read_iff _ _ _).mp parsed
        have final : next = { cursor with position := cursor.limit } := by
          have consumed := source.consumes
          cases cursor
          cases next
          simp_all [Cursor.Consumes, Cursor.advance]
        rw [← final]
        exact source
      · simp [readExact, parsed, exact] at decoded
  · intro specified
    have parsed := (read_iff _ _ _).mpr specified
    simp [readExact, parsed]

/-- Source and native retained fields coincide under the established unsigned-money premises. -/
theorem sourceFields_eq_nativeFields_of_monetary (maxMoney : Int)
    (maximumBelowSign : maxMoney < 9_223_372_036_854_775_808) (view : View)
    (oldMoney : sourceMonetary maxMoney view.vpubOld = true)
    (newMoney : sourceMonetary maxMoney view.vpubNew = true) :
    sourceFields view = nativeFields view := by
  change Zcash.Pools.Sprout.Fields.sourceFields view.toScalars =
    Zcash.Pools.Sprout.Fields.nativeFields view.toScalars
  exact Zcash.Pools.Sprout.Fields.sourceFields_eq_nativeFields_of_monetary
    maxMoney maximumBelowSign view.toScalars oldMoney newMoney

/-- All derived opaque spans are ordered and bounded in the original bytes. -/
theorem ViewWireSpec.opaqueSpansValid {cursor : Cursor} {view : View} {next : Cursor}
    (specified : ViewWireSpec cursor view next) :
    view.proofSpan.ValidFor cursor.bytes ∧ view.firstCiphertextSpan.ValidFor cursor.bytes ∧
      view.secondCiphertextSpan.ValidFor cursor.bytes := by
  have consumed := specified.consumes
  have offsets := specified.fixedOffsets
  have endpoint := consumed.position_eq
  simp [wireBytes] at endpoint
  have sourceBound := consumed.2.2
  have sourceBytes := consumed.1.2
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

/-- Materialization of a specified view always meets the fixed opaque widths. -/
theorem ViewWireSpec.materialize_wellFormed {cursor : Cursor} {view : View} {next : Cursor}
    (specified : ViewWireSpec cursor view next) : (View.materialize cursor.bytes view).WellFormed := by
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
    rw [endpoint]
    simp [ciphertextBytes]

theorem ViewWireSpec.replace_source {cursor next replacement : Cursor} {view : View}
    (source : ViewWireSpec cursor view next) (frame : cursor.Replacement next replacement) :
    ViewWireSpec replacement view { replacement with position := next.position } := by
  rcases source with ⟨spanStart, spanStop, afterScalars, afterProof, afterCiphertext0,
    scalars, proof, ciphertext0, ciphertext1⟩
  have scalarPosition := scalars.consumes.position_eq
  have proofPosition := proof.1.position_eq
  have ciphertext0Position := ciphertext0.1.position_eq
  have ciphertext1Position := ciphertext1.1.position_eq
  simp [Zcash.Pools.Sprout.Fields.scalarBytes, proofBytes, ciphertextBytes] at scalarPosition proofPosition ciphertext0Position ciphertext1Position
  obtain ⟨scalarFrame, tail⟩ := frame.split scalars.consumes.advances (by omega)
  obtain ⟨proofFrame, tail⟩ := tail.split proof.1.advances (by omega)
  obtain ⟨ciphertext0Frame, ciphertext1Frame⟩ :=
    tail.split ciphertext0.1.advances (by omega)
  exact ⟨spanStart.trans frame.start_eq.symm, spanStop, _, _, _,
    scalars.replace_source scalarFrame, proof.replace_source proofFrame,
    ciphertext0.replace_source ciphertext0Frame, ciphertext1.replace_source ciphertext1Frame⟩

/-- Replacing equal raw source bytes preserves every materialized opaque component. -/
theorem ViewWireSpec.materialize_replace_source
    {cursor next replacement : Cursor} {view : View}
    (source : ViewWireSpec cursor view next) (frame : cursor.Replacement next replacement) :
    View.materialize replacement.bytes view = View.materialize cursor.bytes view := by
  have valid := source.opaqueSpansValid
  have offsets := source.fixedOffsets
  have endpoint := source.consumes.position_eq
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
    omega)
  have ciphertext0Extract := sameExtract view.firstCiphertextSpan valid.2.1 (by
    change cursor.position ≤ view.firstCiphertextSpan.start ∧
      view.firstCiphertextSpan.stop ≤ next.position
    rw [offsets.2.2.1, offsets.2.2.2.1]
    omega)
  have ciphertext1Extract := sameExtract view.secondCiphertextSpan valid.2.2 (by
    change cursor.position ≤ view.secondCiphertextSpan.start ∧
      view.secondCiphertextSpan.stop ≤ next.position
    rw [offsets.2.2.2.2.1, offsets.2.2.2.2.2]
    omega)
  simp [View.materialize, proofExtract, ciphertext0Extract, ciphertext1Extract]

/-- Prefix parsing depends only on its consumed interval. -/
theorem read_locality {cursor next replacement : Cursor} {view : View}
    (decoded : read cursor = .ok (view, next)) (frame : cursor.Replacement next replacement) :
    read replacement = .ok (view, { replacement with position := next.position }) ∧
      View.materialize replacement.bytes view = View.materialize cursor.bytes view := by
  have source := (read_iff _ _ _).mp decoded
  exact ⟨(read_iff _ _ _).mpr (source.replace_source frame),
    source.materialize_replace_source frame⟩

private theorem replayOpaque {start cursor next : Cursor} {out : ByteArray} {span : Span}
    {width : Nat} (replay : AppendReplay start cursor out)
    (source : BytesSpec width cursor span next) :
    AppendReplay start next (out.fastAppend (span.extract start.bytes)) := by
  apply replay.fixed source.1 (ByteArray.fastAppend_eq ..)
  rw [replay.sameBytes] at ⊢
  exact (replay.sameBytes ▸ bytesSpec_extract source).symm

/-- The writer recovers every consumed Groth16 JoinSplit byte in protocol order. -/
theorem ViewWireSpec.append_reconstruct {cursor next : Cursor} {view : View}
    (source : ViewWireSpec cursor view next) :
    append ByteArray.empty (View.materialize cursor.bytes view) =
      cursor.bytes.extract cursor.position next.position := by
  obtain ⟨_, _, afterScalars, _, _, scalars, proof, ciphertext0, ciphertext1⟩ := source
  have scalarReplay : AppendReplay cursor afterScalars
      (Zcash.Pools.Sprout.Fields.append ByteArray.empty view.toScalars) :=
    ⟨scalars.consumes.bytes_eq, scalars.consumes.advances.position_le, scalars.append_reconstruct⟩
  have allBytes := replayOpaque (replayOpaque (replayOpaque scalarReplay proof) ciphertext0) ciphertext1
  exact allBytes.original

/-- Appending one Groth16 JoinSplit preserves bytes already written. -/
theorem append_prefix (out : ByteArray) (value : Value) :
    append out value = out ++ append ByteArray.empty value := by
  unfold append
  rw [Zcash.Pools.Sprout.Fields.append_prefix]
  simp only [ByteArray.fastAppend_eq, ByteArray.append_assoc]

theorem encode_eq_some_iff (value : Value) (bytes : ByteArray) :
    encode value = some bytes ↔ value.WellFormed ∧ append ByteArray.empty value = bytes := by
  by_cases shaped : value.WellFormed <;> simp [encode, shaped]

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

private theorem extract_payload (leadingBytes payload suffix : ByteArray) :
    (leadingBytes ++ (payload ++ suffix)).extract leadingBytes.size
      (leadingBytes.size + payload.size) = payload := by
  calc
    (leadingBytes ++ (payload ++ suffix)).extract leadingBytes.size
        (leadingBytes.size + payload.size) =
        (payload ++ suffix).extract 0 payload.size := by
          simpa only [Nat.add_zero, ByteArray.size_append] using
            ByteArray.extract_append_size_add (a := leadingBytes) (b := payload ++ suffix) (i := 0)
              (j := payload.size)
    _ = payload := ByteArray.extract_append_eq_left (a := payload) (b := suffix) rfl
private theorem span_extract_payload_frame (leadingBytes payload suffix frame : ByteArray)
    (frameEq : leadingBytes ++ (payload ++ suffix) = frame) :
    ({ start := leadingBytes.size, stop := leadingBytes.size + payload.size } : Span).extract frame =
      payload := by
  rw [← frameEq]
  exact extract_payload leadingBytes payload suffix

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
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
  rcases value with ⟨scalars, proof, ciphertexts⟩
  rcases ciphertexts with ⟨ciphertext0, ciphertext1⟩
  rcases wellFormed with ⟨proofLength, ciphertext0Length, ciphertext1Length⟩
  let value : Value := ⟨scalars, proof, (ciphertext0, ciphertext1)⟩
  let p1 := Zcash.Pools.Sprout.Fields.append leading scalars
  let p2 := p1.fastAppend proof
  let p3 := p2.fastAppend ciphertext0
  let p4 := p3.fastAppend ciphertext1
  let frame := p4 ++ suffix
  let scalarTail := proof ++ (ciphertext0 ++ (ciphertext1 ++ suffix))
  let tail2 := ciphertext0 ++ (ciphertext1 ++ suffix)
  let tail3 := ciphertext1 ++ suffix
  have p4Append : p4 = append leading value := by rfl
  have frameContract : frame = leading ++ append ByteArray.empty value ++ suffix := by
    change p4 ++ suffix = leading ++ append ByteArray.empty value ++ suffix
    rw [p4Append, append_prefix]
  have p1Eq : p1 = leading ++ Zcash.Pools.Sprout.Fields.append ByteArray.empty scalars := by
    exact Zcash.Pools.Sprout.Fields.append_prefix leading scalars
  have p2Eq : p2 = p1 ++ proof := by simp [p2, ByteArray.fastAppend_eq]
  have p3Eq : p3 = p2 ++ ciphertext0 := by simp [p3, ByteArray.fastAppend_eq]
  have p4Eq : p4 = p3 ++ ciphertext1 := by simp [p4, ByteArray.fastAppend_eq]
  have p4Frame : p4 ++ suffix = frame := rfl
  have p3Frame : p3 ++ tail3 = frame := by
    change p3 ++ (ciphertext1 ++ suffix) = frame
    rw [← ByteArray.append_assoc, ← p4Eq, p4Frame]
  have p2Frame : p2 ++ tail2 = frame := by
    change p2 ++ (ciphertext0 ++ (ciphertext1 ++ suffix)) = frame
    rw [← ByteArray.append_assoc, ← p3Eq, p3Frame]
  have p1Frame : p1 ++ scalarTail = frame := by
    change p1 ++ (proof ++ (ciphertext0 ++ (ciphertext1 ++ suffix))) = frame
    rw [← ByteArray.append_assoc, ← p2Eq, p2Frame]
  let c0 : Cursor := { bytes := frame, position := leading.size, limit := frame.size }
  let c1 : Cursor := { bytes := frame, position := p1.size, limit := frame.size }
  let c2 : Cursor := { bytes := frame, position := p2.size, limit := frame.size }
  let c3 : Cursor := { bytes := frame, position := p3.size, limit := frame.size }
  let c4 : Cursor := { bytes := frame, position := p4.size, limit := frame.size }
  have p1Position : p1.size = leading.size + 304 := by
    simp [p1, Zcash.Pools.Sprout.Fields.append, Zcash.Pools.Sprout.Fields.appendUInt64,
      Hash32.appendWireBytes, appendLE_size]
  have p2Position : p2.size = leading.size + 496 := by
    simp [p2, ByteArray.fastAppend_eq, ByteArray.size_append, p1Position, proofLength, proofBytes]
  have p3Position : p3.size = leading.size + 1097 := by
    simp [p3, ByteArray.fastAppend_eq, ByteArray.size_append, p2Position, ciphertext0Length,
      ciphertextBytes]
  have p4Position : p4.size = leading.size + 1698 := by
    simp [p4, ByteArray.fastAppend_eq, ByteArray.size_append, p3Position, ciphertext1Length,
      ciphertextBytes]
  have scalarRaw := Zcash.Pools.Sprout.Fields.append_spec_with_suffix leading scalarTail scalars
  rw [← p1Eq, p1Frame] at scalarRaw
  have scalarSpec : Zcash.Pools.Sprout.Fields.ScalarWireSpec c0 scalars c1 := by
    simpa [c0, c1, p1Eq] using scalarRaw
  have proofSpec := bytes_spec_in_frame p1 proof tail2 frame p2Frame
  have ciphertext0Spec := bytes_spec_in_frame p2 ciphertext0 tail3 frame p3Frame
  have ciphertext1Spec := bytes_spec_in_frame p3 ciphertext1 suffix frame p4Frame
  have proofSpec' : BytesSpec proofBytes c1
      { start := p1.size, stop := p2.size } c2 := by
    simpa [c1, c2, p2, appendBytes, ByteArray.fastAppend_eq, proofLength, proofBytes] using proofSpec
  have ciphertext0Spec' : BytesSpec ciphertextBytes c2
      { start := p2.size, stop := p3.size } c3 := by
    simpa [c2, c3, p3, appendBytes, ByteArray.fastAppend_eq, ciphertext0Length,
      ciphertextBytes] using ciphertext0Spec
  have ciphertext1Spec' : BytesSpec ciphertextBytes c3
      { start := p3.size, stop := p4.size } c4 := by
    simpa [c3, c4, p4, appendBytes, ByteArray.fastAppend_eq, ciphertext1Length,
      ciphertextBytes] using ciphertext1Spec
  let view : View := ⟨scalars, { start := leading.size, stop := p4.size }⟩
  have proofSpanEq : view.proofSpan = { start := p1.size, stop := p2.size } := by
    simp [view, View.proofSpan, p1Position, p2Position, scalarBytes,
      Zcash.Pools.Sprout.Fields.scalarBytes, proofBytes]
  have ciphertext0SpanEq : view.firstCiphertextSpan = { start := p2.size, stop := p3.size } := by
    simp [view, View.firstCiphertextSpan, p2Position, p3Position, scalarBytes,
      Zcash.Pools.Sprout.Fields.scalarBytes, proofBytes, ciphertextBytes]
  have ciphertext1SpanEq : view.secondCiphertextSpan = { start := p3.size, stop := p4.size } := by
    simp [view, View.secondCiphertextSpan, p3Position, p4Position, scalarBytes,
      Zcash.Pools.Sprout.Fields.scalarBytes, proofBytes, ciphertextBytes]
  have encodedSize : (append leading value).size =
      leading.size + (append ByteArray.empty value).size := by
    rw [append_prefix]
    simp [ByteArray.size_append]
  have nextPosition : p4.size =
      leading.size + (append ByteArray.empty value).size := by
    rw [p4Append, encodedSize]
  have specified : ViewWireSpec c0 view c4 := by
    refine ⟨rfl, rfl, c1, c2, c3, scalarSpec, ?_, ?_, ?_⟩
    · rw [proofSpanEq]
      exact proofSpec'
    · rw [ciphertext0SpanEq]
      exact ciphertext0Spec'
    · rw [ciphertext1SpanEq]
      exact ciphertext1Spec'
  have proofFrame : p1 ++ (proof ++ tail2) = frame := by
    simpa [scalarTail] using p1Frame
  have ciphertext0Frame : p2 ++ (ciphertext0 ++ tail3) = frame := by
    simpa [tail2] using p2Frame
  have ciphertext1Frame : p3 ++ (ciphertext1 ++ suffix) = frame := by
    simpa [tail3] using p3Frame
  have proofExtract : ({ start := p1.size, stop := p2.size } : Span).extract frame = proof := by
    have stop : p2.size = p1.size + proof.size := by rw [p2Eq]; simp
    rw [stop]
    exact span_extract_payload_frame p1 proof tail2 frame proofFrame
  have ciphertext0Extract : ({ start := p2.size, stop := p3.size } : Span).extract frame =
      ciphertext0 := by
    have stop : p3.size = p2.size + ciphertext0.size := by rw [p3Eq]; simp
    rw [stop]
    exact span_extract_payload_frame p2 ciphertext0 tail3 frame ciphertext0Frame
  have ciphertext1Extract : ({ start := p3.size, stop := p4.size } : Span).extract frame =
      ciphertext1 := by
    have stop : p4.size = p3.size + ciphertext1.size := by rw [p4Eq]; simp
    rw [stop]
    exact span_extract_payload_frame p3 ciphertext1 suffix frame ciphertext1Frame
  refine ⟨view, ?_, ?_⟩
  · rw [← frameContract]
    simpa only [c0, c4, nextPosition] using specified
  · rw [← frameContract]
    unfold View.materialize
    rw [proofSpanEq, ciphertext0SpanEq, ciphertext1SpanEq,
      proofExtract, ciphertext0Extract, ciphertext1Extract]


/-- An exact value-level witness supplies the corresponding exact parser readback. -/
theorem readExact_of_wireSpec {cursor : Cursor} {value : Value}
    (specified : WireSpec cursor value { cursor with position := cursor.limit }) :
    ∃ view, readExact cursor = .ok view ∧ View.materialize cursor.bytes view = value := by
  rcases specified with ⟨view, source, materialized⟩
  refine ⟨view, (readExact_iff _ _).mpr ?_, materialized⟩
  simpa using source

/-- Checked encoding has a complete exact parser readback witness. -/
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
      (append_value_spec_with_suffix ByteArray.empty ByteArray.empty value wellFormed))

/-- Counted source values can be unmaterialized without changing their order. -/
theorem counted_views {cursor next : Cursor} {values : List Value}
    (source : CountedSpec WireSpec cursor values next) :
    ∃ views, CountedSpec ViewWireSpec cursor views next ∧
      views.map (View.materialize cursor.bytes) = values :=
  CountedSpec.unmaterialize source View.materialize elementMinimum (fun h => h)

end Zcash.Pools.Sprout.Groth16Wire
