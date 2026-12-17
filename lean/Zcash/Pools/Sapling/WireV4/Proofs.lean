module

public import Lean.Elab.Tactic.Omega
public import Zcash.Encoding.Fields.ReconstructionProofs
public import Zcash.Encoding.Words.Proofs
public import Zcash.Pools.Sapling.WireV4.Exec

@[expose] public section

namespace Zcash.Pools.Sapling.WireV4

open Zcash.Encoding.Fields Zcash.Encoding.Words Zcash.Types

attribute [local simp] bind pure Functor.map Except.bind Except.map Except.pure

private theorem appendLE_prepend (prefixBytes out : ByteArray) (width value : Nat) :
    appendLE (prefixBytes ++ out) width value = prefixBytes ++ appendLE out width value := by
  rw [appendLE_prefix (prefixBytes ++ out), appendLE_prefix out, ByteArray.append_assoc]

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

namespace Spend
/-- The spend view begins exactly at its source cursor. -/
theorem ViewWireSpec.span_start {cursor : Cursor} {view : View} {next : Cursor}
    (specified : ViewWireSpec cursor view next) : view.span.start = cursor.position :=
  specified.1

/-- The spend view ends exactly at its source successor cursor. -/
theorem ViewWireSpec.span_stop {cursor : Cursor} {view : View} {next : Cursor}
    (specified : ViewWireSpec cursor view next) : view.span.stop = next.position :=
  specified.2.1


/-- The independent V4 spend grammar has its literal fixed width. -/
theorem ViewWireSpec.consumes {cursor : Cursor} {view : View} {next : Cursor}
    (specified : ViewWireSpec cursor view next) : cursor.Consumes next 384 := by
  rcases specified with ⟨spanStart, spanStop, afterCv, afterAnchor, afterNullifier, afterRk,
    afterProof, cv, anchor, nullifier, rk, proof, spendAuthSig⟩
  rcases cv with ⟨cvRaw, cvLE, cvEq⟩
  rcases anchor with ⟨anchorRaw, anchorLE, anchorEq⟩
  rcases nullifier with ⟨nullifierRaw, nullifierLE, nullifierEq⟩
  rcases rk with ⟨rkRaw, rkLE, rkEq⟩
  have scalars := Cursor.Consumes.trans (Cursor.Consumes.trans
    (Cursor.Consumes.trans cvLE.1 anchorLE.1) nullifierLE.1) rkLE.1
  have combined := Cursor.Consumes.trans (Cursor.Consumes.trans scalars proof.1) spendAuthSig.1
  simpa [proofBytes, spendAuthSigBytes] using combined

/-- The spend relation supplies the positive count minimum used by V4 counted fields. -/
theorem elementMinimum : ElementMinimum 384 ViewWireSpec := by
  intro cursor view next specified
  have consumed := specified.consumes
  refine ⟨consumed.1, consumed.bytes_eq, consumed.limit_eq, ?_, consumed.2.2⟩
  rw [consumed.position_eq]
  omega

/-- Every V4 spend source instance fixes the proof and signature coordinates. -/
theorem ViewWireSpec.fixedOffsets {cursor : Cursor} {view : View} {next : Cursor}
    (specified : ViewWireSpec cursor view next) :
    view.proofSpan.start = cursor.position + 128 ∧
      view.proofSpan.stop = cursor.position + 320 ∧
        view.spendAuthSigSpan.start = cursor.position + 320 ∧
          view.spendAuthSigSpan.stop = next.position := by
  have consumed := specified.consumes
  rcases specified with ⟨spanStart, spanStop, afterCv, afterAnchor, afterNullifier, afterRk,
    afterProof, cv, anchor, nullifier, rk, proof, spendAuthSig⟩
  rcases cv with ⟨cvRaw, cvLE, cvEq⟩
  rcases anchor with ⟨anchorRaw, anchorLE, anchorEq⟩
  rcases nullifier with ⟨nullifierRaw, nullifierLE, nullifierEq⟩
  rcases rk with ⟨rkRaw, rkLE, rkEq⟩
  rcases proof with ⟨proofConsumes, proofStart, proofStop⟩
  rcases spendAuthSig with ⟨spendAuthSigConsumes, spendAuthSigStart, spendAuthSigStop⟩
  have cvPosition := cvLE.1.position_eq
  have anchorPosition := anchorLE.1.position_eq
  have nullifierPosition := nullifierLE.1.position_eq
  have rkPosition := rkLE.1.position_eq
  have proofPosition := proofConsumes.position_eq
  have spendAuthSigPosition := spendAuthSigConsumes.position_eq
  simp [proofBytes, spendAuthSigBytes] at proofPosition spendAuthSigPosition
  unfold View.proofSpan at proofStart proofStop ⊢
  unfold View.spendAuthSigSpan at spendAuthSigStart spendAuthSigStop ⊢
  omega

/-- The complete span of a specified V4 spend is exactly 384 bytes. -/
theorem ViewWireSpec.span_length {cursor : Cursor} {view : View} {next : Cursor}
    (specified : ViewWireSpec cursor view next) : view.span.length = 384 := by
  have consumed := specified.consumes
  unfold Span.length
  rw [specified.1, specified.2.1, consumed.position_eq]
  simp
/-- The executable V4 spend parser is equivalent to the independently ordered grammar. -/
theorem read_iff (cursor : Cursor) (view : View) (next : Cursor) :
    read cursor = .ok (view, next) ↔ ViewWireSpec cursor view next := by
  constructor
  · intro decoded
    by_cases available : wireBytes ≤ cursor.remaining
    · cases cvDecoded : readHash32 cursor with
      | error error => simp [read, available, cvDecoded] at decoded
      | ok cvResult =>
        rcases cvResult with ⟨cv, afterCv⟩
        cases anchorDecoded : readHash32 afterCv with
        | error error => simp [read, available, cvDecoded, anchorDecoded] at decoded
        | ok anchorResult =>
          rcases anchorResult with ⟨anchor, afterAnchor⟩
          cases nullifierDecoded : readHash32 afterAnchor with
          | error error => simp [read, available, cvDecoded, anchorDecoded, nullifierDecoded] at decoded
          | ok nullifierResult =>
            rcases nullifierResult with ⟨nullifier, afterNullifier⟩
            cases rkDecoded : readHash32 afterNullifier with
            | error error => simp [read, available, cvDecoded, anchorDecoded, nullifierDecoded, rkDecoded] at decoded
            | ok rkResult =>
              rcases rkResult with ⟨rk, afterRk⟩
              cases proofDecoded : consume proofBytes afterRk with
              | error error => simp [read, available, cvDecoded, anchorDecoded, nullifierDecoded, rkDecoded, proofDecoded] at decoded
              | ok afterProof =>
                cases spendAuthSigDecoded : consume spendAuthSigBytes afterProof with
                | error error => simp [read, available, cvDecoded, anchorDecoded, nullifierDecoded, rkDecoded, proofDecoded, spendAuthSigDecoded] at decoded
                | ok afterSpendAuthSig =>
                  let parsed : View :=
                    { span := { start := cursor.position, stop := afterSpendAuthSig.position }
                      cv, anchor, nullifier, rk }
                  have same : (parsed, afterSpendAuthSig) = (view, next) := by
                    simpa [parsed, read, available, cvDecoded, anchorDecoded, nullifierDecoded,
                      rkDecoded, proofDecoded, spendAuthSigDecoded] using decoded
                  obtain ⟨viewEq, nextEq⟩ := Prod.mk.inj same
                  subst view
                  subst next
                  dsimp [parsed]
                  obtain ⟨cvRaw, cvLE, cvEq⟩ :=
                    (Zcash.Encoding.Words.readHash32_iff cursor cv afterCv).mp cvDecoded
                  obtain ⟨anchorRaw, anchorLE, anchorEq⟩ :=
                    (Zcash.Encoding.Words.readHash32_iff afterCv anchor afterAnchor).mp anchorDecoded
                  obtain ⟨nullifierRaw, nullifierLE, nullifierEq⟩ :=
                    (Zcash.Encoding.Words.readHash32_iff afterAnchor nullifier afterNullifier).mp nullifierDecoded
                  obtain ⟨rkRaw, rkLE, rkEq⟩ :=
                    (Zcash.Encoding.Words.readHash32_iff afterNullifier rk afterRk).mp rkDecoded
                  have proofConsumes := (consume_iff proofBytes afterRk afterProof).mp proofDecoded
                  have spendAuthSigConsumes :=
                    (consume_iff spendAuthSigBytes afterProof afterSpendAuthSig).mp spendAuthSigDecoded
                  have cvPosition := cvLE.1.position_eq
                  have anchorPosition := anchorLE.1.position_eq
                  have nullifierPosition := nullifierLE.1.position_eq
                  have rkPosition := rkLE.1.position_eq
                  have proofPosition := proofConsumes.position_eq
                  have spendAuthSigPosition := spendAuthSigConsumes.position_eq
                  simp [proofBytes, spendAuthSigBytes] at proofPosition spendAuthSigPosition
                  refine ⟨rfl, rfl, afterCv, afterAnchor, afterNullifier, afterRk, afterProof,
                    ⟨cvRaw, cvLE, cvEq⟩, ⟨anchorRaw, anchorLE, anchorEq⟩,
                    ⟨nullifierRaw, nullifierLE, nullifierEq⟩, ⟨rkRaw, rkLE, rkEq⟩, ?_, ?_⟩
                  · refine ⟨proofConsumes, ?_, ?_⟩
                    · change cursor.position + 128 = afterRk.position
                      omega
                    · change cursor.position + 320 = afterProof.position
                      omega
                  · refine ⟨spendAuthSigConsumes, ?_, ?_⟩
                    · change cursor.position + 320 = afterProof.position
                      omega
                    · change cursor.position + 384 = afterSpendAuthSig.position
                      omega
    · simp [read, available] at decoded
  · intro specified
    have consumed := specified.consumes
    have available : wireBytes ≤ cursor.remaining := by
      have fits := consumed.fits
      have endpoint := consumed.position_eq
      unfold Cursor.remaining
      simp [wireBytes]
      omega
    rcases specified with ⟨spanStart, spanStop, afterCv, afterAnchor, afterNullifier, afterRk,
      afterProof, cv, anchor, nullifier, rk, proof, spendAuthSig⟩
    rcases view with ⟨span, viewCv, viewAnchor, viewNullifier, viewRk⟩
    rcases span with ⟨spanStart', spanStop'⟩
    change spanStart' = cursor.position at spanStart
    change spanStop' = next.position at spanStop
    subst spanStart'
    subst spanStop'
    have cvDecoded := (Zcash.Encoding.Words.readHash32_iff cursor viewCv afterCv).mpr cv
    have anchorDecoded := (Zcash.Encoding.Words.readHash32_iff afterCv viewAnchor afterAnchor).mpr anchor
    have nullifierDecoded :=
      (Zcash.Encoding.Words.readHash32_iff afterAnchor viewNullifier afterNullifier).mpr nullifier
    have rkDecoded := (Zcash.Encoding.Words.readHash32_iff afterNullifier viewRk afterRk).mpr rk
    have proofDecoded := (consume_iff proofBytes afterRk afterProof).mpr proof.1
    have spendAuthSigDecoded := (consume_iff spendAuthSigBytes afterProof next).mpr spendAuthSig.1
    simp [read, available, cvDecoded, anchorDecoded, nullifierDecoded, rkDecoded, proofDecoded,
      spendAuthSigDecoded]

/-- Exact V4 spend framing accepts precisely a complete bounded source view. -/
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

/-- All opaque V4 spend ranges are valid in the specified source backing array. -/
theorem ViewWireSpec.opaqueSpansValid {cursor : Cursor} {view : View} {next : Cursor}
    (specified : ViewWireSpec cursor view next) :
    view.proofSpan.ValidFor cursor.bytes ∧ view.spendAuthSigSpan.ValidFor cursor.bytes := by
  have consumed := specified.consumes
  have offsets := specified.fixedOffsets
  have sourceBound := consumed.2.2
  have sourceBytes := consumed.1.2
  have endpoint := consumed.position_eq
  constructor
  · constructor
    · rw [offsets.1, offsets.2.1]
      omega
    · rw [offsets.2.1]
      omega
  · constructor
    · rw [offsets.2.2.1, offsets.2.2.2]
      omega
    · rw [offsets.2.2.2]
      exact Nat.le_trans sourceBound sourceBytes

/-- A specified V4 spend materializes to fields of the writer's fixed widths. -/
theorem ViewWireSpec.materialize_wellFormed {cursor : Cursor} {view : View} {next : Cursor}
    (specified : ViewWireSpec cursor view next) :
    (View.materialize cursor.bytes view).WellFormed := by
  have valid := specified.opaqueSpansValid
  have offsets := specified.fixedOffsets
  have endpoint := specified.consumes.position_eq
  unfold Value.WellFormed View.materialize
  constructor
  · rw [Span.extract_size valid.1]
    unfold Span.length
    rw [offsets.1, offsets.2.1]
    simp [proofBytes]
  · rw [Span.extract_size valid.2]
    unfold Span.length
    rw [offsets.2.2.1, offsets.2.2.2, endpoint]
    simp [spendAuthSigBytes]

/-- A spend grammar transports unchanged across equal replacement source bytes. -/
theorem ViewWireSpec.replace_source {cursor next replacement : Cursor} {view : View}
    (source : ViewWireSpec cursor view next) (frame : cursor.Replacement next replacement) :
    ViewWireSpec replacement view { replacement with position := next.position } := by
  rcases source with ⟨spanStart, spanStop, afterCv, afterAnchor, afterNullifier, afterRk,
    afterProof, cv, anchor, nullifier, rk, proof, spendAuthSig⟩
  rcases cv with ⟨cvRaw, cvLE, cvEq⟩
  rcases anchor with ⟨anchorRaw, anchorLE, anchorEq⟩
  rcases nullifier with ⟨nullifierRaw, nullifierLE, nullifierEq⟩
  rcases rk with ⟨rkRaw, rkLE, rkEq⟩
  have cvPosition := cvLE.1.position_eq
  have anchorPosition := anchorLE.1.position_eq
  have nullifierPosition := nullifierLE.1.position_eq
  have rkPosition := rkLE.1.position_eq
  have proofPosition := proof.1.position_eq
  have spendAuthSigPosition := spendAuthSig.1.position_eq
  simp [proofBytes, spendAuthSigBytes] at proofPosition spendAuthSigPosition
  obtain ⟨cvFrame, tail⟩ := frame.split cvLE.1.advances (by omega)
  obtain ⟨anchorFrame, tail⟩ := tail.split anchorLE.1.advances (by omega)
  obtain ⟨nullifierFrame, tail⟩ := tail.split nullifierLE.1.advances (by omega)
  obtain ⟨rkFrame, tail⟩ := tail.split rkLE.1.advances (by omega)
  obtain ⟨proofFrame, spendAuthSigFrame⟩ := tail.split proof.1.advances (by omega)
  exact ⟨spanStart.trans frame.start_eq.symm, spanStop, _, _, _, _, _,
    ⟨cvRaw, cvLE.replace_source cvFrame, cvEq⟩,
    ⟨anchorRaw, anchorLE.replace_source anchorFrame, anchorEq⟩,
    ⟨nullifierRaw, nullifierLE.replace_source nullifierFrame, nullifierEq⟩,
    ⟨rkRaw, rkLE.replace_source rkFrame, rkEq⟩,
    proof.replace_source proofFrame, spendAuthSig.replace_source spendAuthSigFrame⟩

/-- Materialized V4 spend data is unchanged by replacement of an equal source range. -/
theorem ViewWireSpec.materialize_replace_source {cursor next replacement : Cursor} {view : View}
    (source : ViewWireSpec cursor view next) (frame : cursor.Replacement next replacement) :
    View.materialize replacement.bytes view = View.materialize cursor.bytes view := by
  have valid := source.opaqueSpansValid
  have offsets := source.fixedOffsets
  have endpoint := source.consumes.position_eq
  have proofExtract := frame.extract_eq valid.1 (by
    rw [offsets.1]
    omega) (by
    rw [offsets.2.1]
    omega)
  have spendAuthSigExtract := frame.extract_eq valid.2 (by
    rw [offsets.2.2.1]
    omega) (by
    rw [offsets.2.2.2]
    omega)
  simp [View.materialize, proofExtract, spendAuthSigExtract]

/-- Appending a V4 spend preserves the prior accumulator exactly. -/
theorem append_prefix (out : ByteArray) (value : Value) :
    append out value = out ++ append ByteArray.empty value := by
  calc
    append out value = append (out ++ ByteArray.empty) value := by simp
    _ = out ++ append ByteArray.empty value := by
      simp only [append, Hash32.appendWireBytes, appendLE_prepend, ByteArray.fastAppend_eq,
        ByteArray.append_assoc]

/-- Checked V4 spend encoding is exactly fixed-width materialization followed by append. -/
theorem encode_eq_some_iff (value : Value) (bytes : ByteArray) :
    encode value = some bytes ↔ value.WellFormed ∧ append ByteArray.empty value = bytes := by
  by_cases shaped : value.WellFormed <;> simp [encode, shaped]

/-- Re-encoding a zero-copy V4 spend view recovers exactly its consumed source bytes. -/
theorem ViewWireSpec.append_reconstruct {cursor next : Cursor} {view : View}
    (source : ViewWireSpec cursor view next) :
    append ByteArray.empty (View.materialize cursor.bytes view) =
      cursor.bytes.extract cursor.position next.position := by
  obtain ⟨_, _, _, _, _, _, _, cv, anchor, nullifier, rk, proof, spendAuthSig⟩ := source
  have scalars := replayHash32 (replayHash32 (replayHash32
    (replayHash32 (AppendReplay.initial cursor) cv) anchor) nullifier) rk
  have allBytes := replayOpaque (replayOpaque scalars proof) spendAuthSig
  exact allBytes.original

/-- Every well-formed V4 spend append has an independent source witness between
arbitrary leading and suffix bytes. -/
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
  rcases value with ⟨cv, anchor, nullifier, rk, proof, spendAuthSig⟩
  rcases wellFormed with ⟨proofLength, spendAuthSigLength⟩
  let value : Value := ⟨cv, anchor, nullifier, rk, proof, spendAuthSig⟩
  let p1 := cv.appendWireBytes leading
  let p2 := anchor.appendWireBytes p1
  let p3 := nullifier.appendWireBytes p2
  let p4 := rk.appendWireBytes p3
  let p5 := p4.fastAppend proof
  let p6 := p5.fastAppend spendAuthSig
  let frame := p6 ++ suffix
  let cvBytes := cv.appendWireBytes ByteArray.empty
  let anchorBytes := anchor.appendWireBytes ByteArray.empty
  let nullifierBytes := nullifier.appendWireBytes ByteArray.empty
  let rkBytes := rk.appendWireBytes ByteArray.empty
  let tail5 := spendAuthSig ++ suffix
  let tail4 := proof ++ tail5
  let tail3 := rkBytes ++ tail4
  let tail2 := nullifierBytes ++ tail3
  let tail1 := anchorBytes ++ tail2
  have p6Append : p6 = append leading value := by rfl
  have frameContract : frame = leading ++ append ByteArray.empty value ++ suffix := by
    change p6 ++ suffix = leading ++ append ByteArray.empty value ++ suffix
    rw [p6Append, append_prefix]
  have p2Eq : p2 = p1 ++ anchorBytes := by
    simpa [p2, anchorBytes, Hash32.appendWireBytes] using appendLE_prefix p1 32 anchor.toNat
  have p3Eq : p3 = p2 ++ nullifierBytes := by
    simpa [p3, nullifierBytes, Hash32.appendWireBytes] using appendLE_prefix p2 32 nullifier.toNat
  have p4Eq : p4 = p3 ++ rkBytes := by
    simpa [p4, rkBytes, Hash32.appendWireBytes] using appendLE_prefix p3 32 rk.toNat
  have p5Eq : p5 = p4 ++ proof := by simp [p5, ByteArray.fastAppend_eq]
  have p6Eq : p6 = p5 ++ spendAuthSig := by simp [p6, ByteArray.fastAppend_eq]
  have previousFrame (before after piece rest : ByteArray)
      (afterEq : after = before ++ piece) (afterFrame : after ++ rest = frame) :
      before ++ (piece ++ rest) = frame := by
    rw [← ByteArray.append_assoc, ← afterEq, afterFrame]
  have p6Frame : p6 ++ suffix = frame := rfl
  have p5Frame : p5 ++ tail5 = frame := by
    simpa [tail5] using (previousFrame p5 p6 spendAuthSig suffix p6Eq p6Frame)
  have p4Frame : p4 ++ tail4 = frame := by
    simpa [tail4] using (previousFrame p4 p5 proof tail5 p5Eq p5Frame)
  have p3Frame : p3 ++ tail3 = frame := by
    simpa [tail3] using (previousFrame p3 p4 rkBytes tail4 p4Eq p4Frame)
  have p2Frame : p2 ++ tail2 = frame := by
    simpa [tail2] using (previousFrame p2 p3 nullifierBytes tail3 p3Eq p3Frame)
  have p1Frame : p1 ++ tail1 = frame := by
    simpa [tail1] using (previousFrame p1 p2 anchorBytes tail2 p2Eq p2Frame)
  let c0 : Cursor := { bytes := frame, position := leading.size, limit := frame.size }
  let c1 : Cursor := { bytes := frame, position := p1.size, limit := frame.size }
  let c2 : Cursor := { bytes := frame, position := p2.size, limit := frame.size }
  let c3 : Cursor := { bytes := frame, position := p3.size, limit := frame.size }
  let c4 : Cursor := { bytes := frame, position := p4.size, limit := frame.size }
  let c5 : Cursor := { bytes := frame, position := p5.size, limit := frame.size }
  have cvSpec := hash32_spec_in_frame leading tail1 frame cv p1Frame
  have anchorSpec := hash32_spec_in_frame p1 tail2 frame anchor p2Frame
  have nullifierSpec := hash32_spec_in_frame p2 tail3 frame nullifier p3Frame
  have rkSpec := hash32_spec_in_frame p3 tail4 frame rk p4Frame
  have proofSpec := bytes_spec_in_frame p4 proof tail5 frame p5Frame
  have spendAuthSigSpec := bytes_spec_in_frame p5 spendAuthSig suffix frame p6Frame
  have proofSpec' : BytesSpec proofBytes c4 { start := p4.size, stop := p5.size } c5 := by
    simpa [c4, c5, p5, appendBytes, ByteArray.fastAppend_eq, proofLength, proofBytes] using proofSpec
  have spendAuthSigSpec' : BytesSpec spendAuthSigBytes c5
      { start := p5.size, stop := p6.size }
      { bytes := frame, position := p6.size, limit := frame.size } := by
    simpa [c5, p6, appendBytes, ByteArray.fastAppend_eq, spendAuthSigLength,
      spendAuthSigBytes] using spendAuthSigSpec
  let view : View :=
    { span := { start := leading.size, stop := p6.size }, cv, anchor, nullifier, rk }
  have p4Position : p4.size = leading.size + 128 := by
    simp [p4, p3, p2, p1, Hash32.appendWireBytes, appendLE_size]
  have p5Position : p5.size = leading.size + 320 := by
    simp [p5, ByteArray.fastAppend_eq, ByteArray.size_append, p4Position, proofLength, proofBytes]
  have p6Position : p6.size = leading.size + 384 := by
    simp [p6, ByteArray.fastAppend_eq, ByteArray.size_append, p5Position, spendAuthSigLength,
      spendAuthSigBytes]
  have proofSpanEq : view.proofSpan = { start := p4.size, stop := p5.size } := by
    simp [view, View.proofSpan, p4Position, p5Position]
  have spendAuthSigSpanEq : view.spendAuthSigSpan = { start := p5.size, stop := p6.size } := by
    simp [view, View.spendAuthSigSpan, p5Position, p6Position]
  have encodedSize : (append leading value).size =
      leading.size + (append ByteArray.empty value).size := by
    rw [append_prefix]
    simp [ByteArray.size_append]
  have nextPosition : p6.size = leading.size + (append ByteArray.empty value).size := by
    rw [p6Append, encodedSize]
  have specified : ViewWireSpec c0 view { bytes := frame, position := p6.size, limit := frame.size } := by
    refine ⟨rfl, rfl, c1, c2, c3, c4, c5, cvSpec, anchorSpec, nullifierSpec, rkSpec, ?_, ?_⟩
    · rw [proofSpanEq]
      exact proofSpec'
    · rw [spendAuthSigSpanEq]
      exact spendAuthSigSpec'
  have proofFrame : frame = p4 ++ (proof ++ tail5) := by
    calc
      frame = p4 ++ tail4 := p4Frame.symm
      _ = p4 ++ (proof ++ tail5) := rfl
  have spendAuthSigFrame : frame = p5 ++ (spendAuthSig ++ suffix) := by
    calc
      frame = p5 ++ tail5 := p5Frame.symm
      _ = p5 ++ (spendAuthSig ++ suffix) := rfl
  have proofExtract : ({ start := p4.size, stop := p5.size } : Span).extract frame = proof := by
    rw [proofFrame]
    simpa [p5Eq] using span_extract_appended p4 proof tail5
  have spendAuthSigExtract : ({ start := p5.size, stop := p6.size } : Span).extract frame = spendAuthSig := by
    rw [spendAuthSigFrame]
    simpa [p6Eq] using span_extract_appended p5 spendAuthSig suffix
  refine ⟨view, ?_, ?_⟩
  · rw [← frameContract]
    simpa only [c0, nextPosition] using specified
  · rw [← frameContract]
    unfold View.materialize
    rw [proofSpanEq, spendAuthSigSpanEq, proofExtract, spendAuthSigExtract]

/-- Exact framing recovers a value from any complete V4 spend source witness. -/
theorem readExact_of_wireSpec {cursor : Cursor} {value : Value}
    (specified : WireSpec cursor value { cursor with position := cursor.limit }) :
    ∃ view, readExact cursor = .ok view ∧ View.materialize cursor.bytes view = value := by
  rcases specified with ⟨view, source, materialized⟩
  refine ⟨view, (readExact_iff cursor view).mpr ?_, materialized⟩
  simpa using source

/-- Every successful checked V4 spend encoding has an exact complete-value readback. -/
theorem readExact_of_encode (value : Value) (bytes : ByteArray)
    (encoded : encode value = some bytes) :
    ∃ view, readExact { bytes, position := 0, limit := bytes.size } = .ok view ∧
      View.materialize bytes view = value := by
  rcases (encode_eq_some_iff value bytes).mp encoded with ⟨wellFormed, bytesEq⟩
  subst bytes
  exact readExact_of_wireSpec (by
    simpa only [ByteArray.empty_append, ByteArray.append_empty, ByteArray.size_empty, Nat.zero_add] using
      (append_value_spec_with_suffix ByteArray.empty ByteArray.empty value wellFormed))

/-- A well-formed V4 spend always serializes to its fixed literal width. -/
theorem append_size (value : Value) (wellFormed : value.WellFormed) :
    (append ByteArray.empty value).size = 384 := by
  rcases value with ⟨cv, anchor, nullifier, rk, proof, spendAuthSig⟩
  rcases wellFormed with ⟨proofLength, spendAuthSigLength⟩
  simp [append, Hash32.appendWireBytes, appendLE_size, ByteArray.fastAppend_eq,
    ByteArray.size_append, proofLength, spendAuthSigLength, proofBytes, spendAuthSigBytes]

/-- Recover all zero-copy V4 spend views in a counted source without changing
their order, backing source, or materialized values. -/
theorem counted_views {cursor next : Cursor} {values : List Value}
    (source : CountedSpec WireSpec cursor values next) :
    ∃ views, CountedSpec ViewWireSpec cursor views next ∧
      views.map (View.materialize cursor.bytes) = values :=
  CountedSpec.unmaterialize source View.materialize elementMinimum (fun h => h)

end Spend

namespace Output
/-- The output view begins exactly at its source cursor. -/
theorem ViewWireSpec.span_start {cursor : Cursor} {view : View} {next : Cursor}
    (specified : ViewWireSpec cursor view next) : view.span.start = cursor.position :=
  specified.1

/-- The output view ends exactly at its source successor cursor. -/
theorem ViewWireSpec.span_stop {cursor : Cursor} {view : View} {next : Cursor}
    (specified : ViewWireSpec cursor view next) : view.span.stop = next.position :=
  specified.2.1


/-- The independent V4 output grammar has its literal fixed width. -/
theorem ViewWireSpec.consumes {cursor : Cursor} {view : View} {next : Cursor}
    (specified : ViewWireSpec cursor view next) : cursor.Consumes next 948 := by
  rcases specified with ⟨spanStart, spanStop, afterCv, afterCmu, afterEphemeral, afterEnc,
    afterOut, cv, cmu, ephemeral, encCiphertext, outCiphertext, proof⟩
  rcases cv with ⟨cvRaw, cvLE, cvEq⟩
  rcases cmu with ⟨cmuRaw, cmuLE, cmuEq⟩
  rcases ephemeral with ⟨ephemeralRaw, ephemeralLE, ephemeralEq⟩
  have scalars := Cursor.Consumes.trans (Cursor.Consumes.trans cvLE.1 cmuLE.1) ephemeralLE.1
  have combined := Cursor.Consumes.trans (Cursor.Consumes.trans
    (Cursor.Consumes.trans scalars encCiphertext.1) outCiphertext.1) proof.1
  simpa [encCiphertextBytes, outCiphertextBytes, proofBytes] using combined

/-- The output relation supplies the positive count minimum used by V4 counted fields. -/
theorem elementMinimum : ElementMinimum 948 ViewWireSpec := by
  intro cursor view next specified
  have consumed := specified.consumes
  refine ⟨consumed.1, consumed.bytes_eq, consumed.limit_eq, ?_, consumed.2.2⟩
  rw [consumed.position_eq]
  omega

/-- Every V4 output source instance fixes all encrypted-material and proof coordinates. -/
theorem ViewWireSpec.fixedOffsets {cursor : Cursor} {view : View} {next : Cursor}
    (specified : ViewWireSpec cursor view next) :
    view.encCiphertextSpan.start = cursor.position + 96 ∧
      view.encCiphertextSpan.stop = cursor.position + 676 ∧
        view.outCiphertextSpan.start = cursor.position + 676 ∧
          view.outCiphertextSpan.stop = cursor.position + 756 ∧
            view.proofSpan.start = cursor.position + 756 ∧
              view.proofSpan.stop = next.position := by
  have consumed := specified.consumes
  rcases specified with ⟨spanStart, spanStop, afterCv, afterCmu, afterEphemeral, afterEnc,
    afterOut, cv, cmu, ephemeral, encCiphertext, outCiphertext, proof⟩
  rcases cv with ⟨cvRaw, cvLE, cvEq⟩
  rcases cmu with ⟨cmuRaw, cmuLE, cmuEq⟩
  rcases ephemeral with ⟨ephemeralRaw, ephemeralLE, ephemeralEq⟩
  rcases encCiphertext with ⟨encConsumes, encStart, encStop⟩
  rcases outCiphertext with ⟨outConsumes, outStart, outStop⟩
  rcases proof with ⟨proofConsumes, proofStart, proofStop⟩
  have cvPosition := cvLE.1.position_eq
  have cmuPosition := cmuLE.1.position_eq
  have ephemeralPosition := ephemeralLE.1.position_eq
  have encPosition := encConsumes.position_eq
  have outPosition := outConsumes.position_eq
  have proofPosition := proofConsumes.position_eq
  simp [encCiphertextBytes, outCiphertextBytes, proofBytes] at encPosition outPosition proofPosition
  unfold View.encCiphertextSpan at encStart encStop ⊢
  unfold View.outCiphertextSpan at outStart outStop ⊢
  unfold View.proofSpan at proofStart proofStop ⊢
  omega

/-- The complete span of a specified V4 output is exactly 948 bytes. -/
theorem ViewWireSpec.span_length {cursor : Cursor} {view : View} {next : Cursor}
    (specified : ViewWireSpec cursor view next) : view.span.length = 948 := by
  have consumed := specified.consumes
  unfold Span.length
  rw [specified.1, specified.2.1, consumed.position_eq]
  simp
/-- The executable V4 output parser is equivalent to the independently ordered grammar. -/
theorem read_iff (cursor : Cursor) (view : View) (next : Cursor) :
    read cursor = .ok (view, next) ↔ ViewWireSpec cursor view next := by
  constructor
  · intro decoded
    by_cases available : wireBytes ≤ cursor.remaining
    · cases cvDecoded : readHash32 cursor with
      | error error => simp [read, available, cvDecoded] at decoded
      | ok cvResult =>
        rcases cvResult with ⟨cv, afterCv⟩
        cases cmuDecoded : readHash32 afterCv with
        | error error => simp [read, available, cvDecoded, cmuDecoded] at decoded
        | ok cmuResult =>
          rcases cmuResult with ⟨cmu, afterCmu⟩
          cases ephemeralDecoded : readHash32 afterCmu with
          | error error => simp [read, available, cvDecoded, cmuDecoded, ephemeralDecoded] at decoded
          | ok ephemeralResult =>
            rcases ephemeralResult with ⟨ephemeralKey, afterEphemeral⟩
            cases encDecoded : consume encCiphertextBytes afterEphemeral with
            | error error => simp [read, available, cvDecoded, cmuDecoded, ephemeralDecoded, encDecoded] at decoded
            | ok afterEnc =>
              cases outDecoded : consume outCiphertextBytes afterEnc with
              | error error => simp [read, available, cvDecoded, cmuDecoded, ephemeralDecoded, encDecoded, outDecoded] at decoded
              | ok afterOut =>
                cases proofDecoded : consume proofBytes afterOut with
                | error error => simp [read, available, cvDecoded, cmuDecoded, ephemeralDecoded, encDecoded, outDecoded, proofDecoded] at decoded
                | ok afterProof =>
                  let parsed : View :=
                    { span := { start := cursor.position, stop := afterProof.position }, cv, cmu, ephemeralKey }
                  have same : (parsed, afterProof) = (view, next) := by
                    simpa [parsed, read, available, cvDecoded, cmuDecoded, ephemeralDecoded,
                      encDecoded, outDecoded, proofDecoded] using decoded
                  obtain ⟨viewEq, nextEq⟩ := Prod.mk.inj same
                  subst view
                  subst next
                  dsimp [parsed]
                  obtain ⟨cvRaw, cvLE, cvEq⟩ :=
                    (Zcash.Encoding.Words.readHash32_iff cursor cv afterCv).mp cvDecoded
                  obtain ⟨cmuRaw, cmuLE, cmuEq⟩ :=
                    (Zcash.Encoding.Words.readHash32_iff afterCv cmu afterCmu).mp cmuDecoded
                  obtain ⟨ephemeralRaw, ephemeralLE, ephemeralEq⟩ :=
                    (Zcash.Encoding.Words.readHash32_iff afterCmu ephemeralKey afterEphemeral).mp ephemeralDecoded
                  have encConsumes := (consume_iff encCiphertextBytes afterEphemeral afterEnc).mp encDecoded
                  have outConsumes := (consume_iff outCiphertextBytes afterEnc afterOut).mp outDecoded
                  have proofConsumes := (consume_iff proofBytes afterOut afterProof).mp proofDecoded
                  have cvPosition := cvLE.1.position_eq
                  have cmuPosition := cmuLE.1.position_eq
                  have ephemeralPosition := ephemeralLE.1.position_eq
                  have encPosition := encConsumes.position_eq
                  have outPosition := outConsumes.position_eq
                  have proofPosition := proofConsumes.position_eq
                  simp [encCiphertextBytes, outCiphertextBytes, proofBytes] at encPosition outPosition proofPosition
                  refine ⟨rfl, rfl, afterCv, afterCmu, afterEphemeral, afterEnc, afterOut,
                    ⟨cvRaw, cvLE, cvEq⟩, ⟨cmuRaw, cmuLE, cmuEq⟩,
                    ⟨ephemeralRaw, ephemeralLE, ephemeralEq⟩, ?_, ?_, ?_⟩
                  · refine ⟨encConsumes, ?_, ?_⟩
                    · change cursor.position + 96 = afterEphemeral.position
                      omega
                    · change cursor.position + 676 = afterEnc.position
                      omega
                  · refine ⟨outConsumes, ?_, ?_⟩
                    · change cursor.position + 676 = afterEnc.position
                      omega
                    · change cursor.position + 756 = afterOut.position
                      omega
                  · refine ⟨proofConsumes, ?_, ?_⟩
                    · change cursor.position + 756 = afterOut.position
                      omega
                    · change cursor.position + 948 = afterProof.position
                      omega
    · simp [read, available] at decoded
  · intro specified
    have consumed := specified.consumes
    have available : wireBytes ≤ cursor.remaining := by
      have fits := consumed.fits
      have endpoint := consumed.position_eq
      unfold Cursor.remaining
      simp [wireBytes]
      omega
    rcases specified with ⟨spanStart, spanStop, afterCv, afterCmu, afterEphemeral, afterEnc,
      afterOut, cv, cmu, ephemeral, encCiphertext, outCiphertext, proof⟩
    rcases view with ⟨span, viewCv, viewCmu, viewEphemeral⟩
    rcases span with ⟨spanStart', spanStop'⟩
    change spanStart' = cursor.position at spanStart
    change spanStop' = next.position at spanStop
    subst spanStart'
    subst spanStop'
    have cvDecoded := (Zcash.Encoding.Words.readHash32_iff cursor viewCv afterCv).mpr cv
    have cmuDecoded := (Zcash.Encoding.Words.readHash32_iff afterCv viewCmu afterCmu).mpr cmu
    have ephemeralDecoded :=
      (Zcash.Encoding.Words.readHash32_iff afterCmu viewEphemeral afterEphemeral).mpr ephemeral
    have encDecoded := (consume_iff encCiphertextBytes afterEphemeral afterEnc).mpr encCiphertext.1
    have outDecoded := (consume_iff outCiphertextBytes afterEnc afterOut).mpr outCiphertext.1
    have proofDecoded := (consume_iff proofBytes afterOut next).mpr proof.1
    simp [read, available, cvDecoded, cmuDecoded, ephemeralDecoded, encDecoded, outDecoded, proofDecoded]

/-- Exact V4 output framing accepts precisely a complete bounded source view. -/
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

/-- All opaque V4 output ranges are valid in the specified source backing array. -/
theorem ViewWireSpec.opaqueSpansValid {cursor : Cursor} {view : View} {next : Cursor}
    (specified : ViewWireSpec cursor view next) :
    view.encCiphertextSpan.ValidFor cursor.bytes ∧
      view.outCiphertextSpan.ValidFor cursor.bytes ∧ view.proofSpan.ValidFor cursor.bytes := by
  have consumed := specified.consumes
  have offsets := specified.fixedOffsets
  have sourceBound := consumed.2.2
  have sourceBytes := consumed.1.2
  have endpoint := consumed.position_eq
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

/-- A specified V4 output materializes to fields of the writer's fixed widths. -/
theorem ViewWireSpec.materialize_wellFormed {cursor : Cursor} {view : View} {next : Cursor}
    (specified : ViewWireSpec cursor view next) :
    (View.materialize cursor.bytes view).WellFormed := by
  have valid := specified.opaqueSpansValid
  have offsets := specified.fixedOffsets
  have endpoint := specified.consumes.position_eq
  unfold Value.WellFormed View.materialize
  constructor
  · rw [Span.extract_size valid.1]
    unfold Span.length
    rw [offsets.1, offsets.2.1]
    simp [encCiphertextBytes]
  constructor
  · rw [Span.extract_size valid.2.1]
    unfold Span.length
    rw [offsets.2.2.1, offsets.2.2.2.1]
    simp [outCiphertextBytes]
  · rw [Span.extract_size valid.2.2]
    unfold Span.length
    rw [offsets.2.2.2.2.1, offsets.2.2.2.2.2, endpoint]
    simp [proofBytes]

/-- An output grammar transports unchanged across equal replacement source bytes. -/
theorem ViewWireSpec.replace_source {cursor next replacement : Cursor} {view : View}
    (source : ViewWireSpec cursor view next) (frame : cursor.Replacement next replacement) :
    ViewWireSpec replacement view { replacement with position := next.position } := by
  rcases source with ⟨spanStart, spanStop, afterCv, afterCmu, afterEphemeral, afterEnc,
    afterOut, cv, cmu, ephemeral, encCiphertext, outCiphertext, proof⟩
  rcases cv with ⟨cvRaw, cvLE, cvEq⟩
  rcases cmu with ⟨cmuRaw, cmuLE, cmuEq⟩
  rcases ephemeral with ⟨ephemeralRaw, ephemeralLE, ephemeralEq⟩
  have cvPosition := cvLE.1.position_eq
  have cmuPosition := cmuLE.1.position_eq
  have ephemeralPosition := ephemeralLE.1.position_eq
  have encPosition := encCiphertext.1.position_eq
  have outPosition := outCiphertext.1.position_eq
  have proofPosition := proof.1.position_eq
  simp [encCiphertextBytes, outCiphertextBytes, proofBytes] at encPosition outPosition proofPosition
  obtain ⟨cvFrame, tail⟩ := frame.split cvLE.1.advances (by omega)
  obtain ⟨cmuFrame, tail⟩ := tail.split cmuLE.1.advances (by omega)
  obtain ⟨ephemeralFrame, tail⟩ := tail.split ephemeralLE.1.advances (by omega)
  obtain ⟨encFrame, tail⟩ := tail.split encCiphertext.1.advances (by omega)
  obtain ⟨outFrame, proofFrame⟩ := tail.split outCiphertext.1.advances (by omega)
  exact ⟨spanStart.trans frame.start_eq.symm, spanStop, _, _, _, _, _,
    ⟨cvRaw, cvLE.replace_source cvFrame, cvEq⟩,
    ⟨cmuRaw, cmuLE.replace_source cmuFrame, cmuEq⟩,
    ⟨ephemeralRaw, ephemeralLE.replace_source ephemeralFrame, ephemeralEq⟩,
    encCiphertext.replace_source encFrame, outCiphertext.replace_source outFrame,
    proof.replace_source proofFrame⟩

/-- Materialized V4 output data is unchanged by replacement of an equal source range. -/
theorem ViewWireSpec.materialize_replace_source {cursor next replacement : Cursor} {view : View}
    (source : ViewWireSpec cursor view next) (frame : cursor.Replacement next replacement) :
    View.materialize replacement.bytes view = View.materialize cursor.bytes view := by
  have valid := source.opaqueSpansValid
  have offsets := source.fixedOffsets
  have endpoint := source.consumes.position_eq
  have encExtract := frame.extract_eq valid.1 (by
    rw [offsets.1]
    omega) (by
    rw [offsets.2.1]
    omega)
  have outExtract := frame.extract_eq valid.2.1 (by
    rw [offsets.2.2.1]
    omega) (by
    rw [offsets.2.2.2.1]
    omega)
  have proofExtract := frame.extract_eq valid.2.2 (by
    rw [offsets.2.2.2.2.1]
    omega) (by
    rw [offsets.2.2.2.2.2]
    omega)
  simp [View.materialize, encExtract, outExtract, proofExtract]

/-- Appending a V4 output preserves the prior accumulator exactly. -/
theorem append_prefix (out : ByteArray) (value : Value) :
    append out value = out ++ append ByteArray.empty value := by
  calc
    append out value = append (out ++ ByteArray.empty) value := by simp
    _ = out ++ append ByteArray.empty value := by
      simp only [append, Hash32.appendWireBytes, appendLE_prepend, ByteArray.fastAppend_eq,
        ByteArray.append_assoc]

/-- Checked V4 output encoding is exactly fixed-width materialization followed by append. -/
theorem encode_eq_some_iff (value : Value) (bytes : ByteArray) :
    encode value = some bytes ↔ value.WellFormed ∧ append ByteArray.empty value = bytes := by
  by_cases shaped : value.WellFormed <;> simp [encode, shaped]

/-- Re-encoding a zero-copy V4 output view recovers exactly its consumed source bytes. -/
theorem ViewWireSpec.append_reconstruct {cursor next : Cursor} {view : View}
    (source : ViewWireSpec cursor view next) :
    append ByteArray.empty (View.materialize cursor.bytes view) =
      cursor.bytes.extract cursor.position next.position := by
  obtain ⟨_, _, _, _, _, _, _, cv, cmu, ephemeral, encCiphertext, outCiphertext, proof⟩ := source
  have scalars := replayHash32 (replayHash32
    (replayHash32 (AppendReplay.initial cursor) cv) cmu) ephemeral
  have allBytes := replayOpaque (replayOpaque (replayOpaque scalars encCiphertext) outCiphertext) proof
  exact allBytes.original

/-- Every well-formed V4 output append has an independent source witness between
arbitrary leading and suffix bytes. -/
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
  rcases value with ⟨cv, cmu, ephemeralKey, encCiphertext, outCiphertext, proof⟩
  rcases wellFormed with ⟨encLength, outLength, proofLength⟩
  let value : Value := ⟨cv, cmu, ephemeralKey, encCiphertext, outCiphertext, proof⟩
  let p1 := cv.appendWireBytes leading
  let p2 := cmu.appendWireBytes p1
  let p3 := ephemeralKey.appendWireBytes p2
  let p4 := p3.fastAppend encCiphertext
  let p5 := p4.fastAppend outCiphertext
  let p6 := p5.fastAppend proof
  let frame := p6 ++ suffix
  let cvBytes := cv.appendWireBytes ByteArray.empty
  let cmuBytes := cmu.appendWireBytes ByteArray.empty
  let ephemeralBytes := ephemeralKey.appendWireBytes ByteArray.empty
  let tail5 := proof ++ suffix
  let tail4 := outCiphertext ++ tail5
  let tail3 := encCiphertext ++ tail4
  let tail2 := ephemeralBytes ++ tail3
  let tail1 := cmuBytes ++ tail2
  have p6Append : p6 = append leading value := by rfl
  have frameContract : frame = leading ++ append ByteArray.empty value ++ suffix := by
    change p6 ++ suffix = leading ++ append ByteArray.empty value ++ suffix
    rw [p6Append, append_prefix]
  have p2Eq : p2 = p1 ++ cmuBytes := by
    simpa [p2, cmuBytes, Hash32.appendWireBytes] using appendLE_prefix p1 32 cmu.toNat
  have p3Eq : p3 = p2 ++ ephemeralBytes := by
    simpa [p3, ephemeralBytes, Hash32.appendWireBytes] using appendLE_prefix p2 32 ephemeralKey.toNat
  have p4Eq : p4 = p3 ++ encCiphertext := by simp [p4, ByteArray.fastAppend_eq]
  have p5Eq : p5 = p4 ++ outCiphertext := by simp [p5, ByteArray.fastAppend_eq]
  have p6Eq : p6 = p5 ++ proof := by simp [p6, ByteArray.fastAppend_eq]
  have previousFrame (before after piece rest : ByteArray)
      (afterEq : after = before ++ piece) (afterFrame : after ++ rest = frame) :
      before ++ (piece ++ rest) = frame := by
    rw [← ByteArray.append_assoc, ← afterEq, afterFrame]
  have p6Frame : p6 ++ suffix = frame := rfl
  have p5Frame : p5 ++ tail5 = frame := by
    simpa [tail5] using (previousFrame p5 p6 proof suffix p6Eq p6Frame)
  have p4Frame : p4 ++ tail4 = frame := by
    simpa [tail4] using (previousFrame p4 p5 outCiphertext tail5 p5Eq p5Frame)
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
  let c5 : Cursor := { bytes := frame, position := p5.size, limit := frame.size }
  have cvSpec := hash32_spec_in_frame leading tail1 frame cv p1Frame
  have cmuSpec := hash32_spec_in_frame p1 tail2 frame cmu p2Frame
  have ephemeralSpec := hash32_spec_in_frame p2 tail3 frame ephemeralKey p3Frame
  have encSpec := bytes_spec_in_frame p3 encCiphertext tail4 frame p4Frame
  have outSpec := bytes_spec_in_frame p4 outCiphertext tail5 frame p5Frame
  have proofSpec := bytes_spec_in_frame p5 proof suffix frame p6Frame
  have encSpec' : BytesSpec encCiphertextBytes c3 { start := p3.size, stop := p4.size } c4 := by
    simpa [c3, c4, p4, appendBytes, ByteArray.fastAppend_eq, encLength, encCiphertextBytes] using encSpec
  have outSpec' : BytesSpec outCiphertextBytes c4 { start := p4.size, stop := p5.size } c5 := by
    simpa [c4, c5, p5, appendBytes, ByteArray.fastAppend_eq, outLength, outCiphertextBytes] using outSpec
  have proofSpec' : BytesSpec proofBytes c5 { start := p5.size, stop := p6.size }
      { bytes := frame, position := p6.size, limit := frame.size } := by
    simpa [c5, p6, appendBytes, ByteArray.fastAppend_eq, proofLength, proofBytes] using proofSpec
  let view : View :=
    { span := { start := leading.size, stop := p6.size }, cv, cmu, ephemeralKey }
  have p3Position : p3.size = leading.size + 96 := by
    simp [p3, p2, p1, Hash32.appendWireBytes, appendLE_size]
  have p4Position : p4.size = leading.size + 676 := by
    simp [p4, ByteArray.fastAppend_eq, ByteArray.size_append, p3Position, encLength, encCiphertextBytes]
  have p5Position : p5.size = leading.size + 756 := by
    simp [p5, ByteArray.fastAppend_eq, ByteArray.size_append, p4Position, outLength, outCiphertextBytes]
  have p6Position : p6.size = leading.size + 948 := by
    simp [p6, ByteArray.fastAppend_eq, ByteArray.size_append, p5Position, proofLength, proofBytes]
  have encSpanEq : view.encCiphertextSpan = { start := p3.size, stop := p4.size } := by
    simp [view, View.encCiphertextSpan, p3Position, p4Position]
  have outSpanEq : view.outCiphertextSpan = { start := p4.size, stop := p5.size } := by
    simp [view, View.outCiphertextSpan, p4Position, p5Position]
  have proofSpanEq : view.proofSpan = { start := p5.size, stop := p6.size } := by
    simp [view, View.proofSpan, p5Position, p6Position]
  have encodedSize : (append leading value).size =
      leading.size + (append ByteArray.empty value).size := by
    rw [append_prefix]
    simp [ByteArray.size_append]
  have nextPosition : p6.size = leading.size + (append ByteArray.empty value).size := by
    rw [p6Append, encodedSize]
  have specified : ViewWireSpec c0 view { bytes := frame, position := p6.size, limit := frame.size } := by
    refine ⟨rfl, rfl, c1, c2, c3, c4, c5, cvSpec, cmuSpec, ephemeralSpec, ?_, ?_, ?_⟩
    · rw [encSpanEq]
      exact encSpec'
    · rw [outSpanEq]
      exact outSpec'
    · rw [proofSpanEq]
      exact proofSpec'
  have encFrame : frame = p3 ++ (encCiphertext ++ tail4) := by
    calc
      frame = p3 ++ tail3 := p3Frame.symm
      _ = p3 ++ (encCiphertext ++ tail4) := rfl
  have outFrame : frame = p4 ++ (outCiphertext ++ tail5) := by
    calc
      frame = p4 ++ tail4 := p4Frame.symm
      _ = p4 ++ (outCiphertext ++ tail5) := rfl
  have proofFrame : frame = p5 ++ (proof ++ suffix) := by
    calc
      frame = p5 ++ tail5 := p5Frame.symm
      _ = p5 ++ (proof ++ suffix) := rfl
  have encExtract : ({ start := p3.size, stop := p4.size } : Span).extract frame = encCiphertext := by
    rw [encFrame]
    simpa [p4Eq] using span_extract_appended p3 encCiphertext tail4
  have outExtract : ({ start := p4.size, stop := p5.size } : Span).extract frame = outCiphertext := by
    rw [outFrame]
    simpa [p5Eq] using span_extract_appended p4 outCiphertext tail5
  have proofExtract : ({ start := p5.size, stop := p6.size } : Span).extract frame = proof := by
    rw [proofFrame]
    simpa [p6Eq] using span_extract_appended p5 proof suffix
  refine ⟨view, ?_, ?_⟩
  · rw [← frameContract]
    simpa only [c0, nextPosition] using specified
  · rw [← frameContract]
    unfold View.materialize
    rw [encSpanEq, outSpanEq, proofSpanEq, encExtract, outExtract, proofExtract]

/-- Exact framing recovers a value from any complete V4 output source witness. -/
theorem readExact_of_wireSpec {cursor : Cursor} {value : Value}
    (specified : WireSpec cursor value { cursor with position := cursor.limit }) :
    ∃ view, readExact cursor = .ok view ∧ View.materialize cursor.bytes view = value := by
  rcases specified with ⟨view, source, materialized⟩
  refine ⟨view, (readExact_iff cursor view).mpr ?_, materialized⟩
  simpa using source

/-- Every successful checked V4 output encoding has an exact complete-value readback. -/
theorem readExact_of_encode (value : Value) (bytes : ByteArray)
    (encoded : encode value = some bytes) :
    ∃ view, readExact { bytes, position := 0, limit := bytes.size } = .ok view ∧
      View.materialize bytes view = value := by
  rcases (encode_eq_some_iff value bytes).mp encoded with ⟨wellFormed, bytesEq⟩
  subst bytes
  exact readExact_of_wireSpec (by
    simpa only [ByteArray.empty_append, ByteArray.append_empty, ByteArray.size_empty, Nat.zero_add] using
      (append_value_spec_with_suffix ByteArray.empty ByteArray.empty value wellFormed))

/-- A well-formed V4 output always serializes to its fixed literal width. -/
theorem append_size (value : Value) (wellFormed : value.WellFormed) :
    (append ByteArray.empty value).size = 948 := by
  rcases value with ⟨cv, cmu, ephemeralKey, encCiphertext, outCiphertext, proof⟩
  rcases wellFormed with ⟨encLength, outLength, proofLength⟩
  simp [append, Hash32.appendWireBytes, appendLE_size, ByteArray.fastAppend_eq,
    ByteArray.size_append, encLength, outLength, proofLength, encCiphertextBytes,
    outCiphertextBytes, proofBytes]

/-- Recover all zero-copy V4 output views in a counted source without changing
their order, backing source, or materialized values. -/
theorem counted_views {cursor next : Cursor} {values : List Value}
    (source : CountedSpec WireSpec cursor values next) :
    ∃ views, CountedSpec ViewWireSpec cursor views next ∧
      views.map (View.materialize cursor.bytes) = values :=
  CountedSpec.unmaterialize source View.materialize elementMinimum (fun h => h)

end Output

end Zcash.Pools.Sapling.WireV4
