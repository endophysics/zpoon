module

public import Zcash.Header.Wire.RefinementProofs

@[expose] public section

namespace Zcash.Header.Wire

open Zcash.Encoding.Fields
open Zcash.Types

attribute [local simp] bind pure Functor.map Except.bind Except.map Except.pure

/-- Transport the complete raw-header grammar to an agreeing replacement source
at the same coordinates. -/
theorem RawHeaderWireSpec.replace_source {cursor : Cursor} {view : View} {next replacement : Cursor}
    (source : RawHeaderWireSpec cursor view next) (frame : cursor.Replacement next replacement) :
    RawHeaderWireSpec replacement { view with cursor := replacement }
      { replacement with position := next.position } := by
  rcases source with ⟨cursorEq, startEq, stopEq, afterVersion, afterParent, afterMerkle,
    afterCommitment, afterTime, afterBits, afterNonce, afterLength, version, parent, merkle,
    commitment, time, bits, nonce, length, solution⟩
  rcases version with ⟨versionRaw, versionLE, versionEq⟩
  rcases parent with ⟨parentRaw, parentLE, parentEq⟩
  rcases merkle with ⟨merkleRaw, merkleLE, merkleEq⟩
  rcases commitment with ⟨commitmentRaw, commitmentLE, commitmentEq⟩
  rcases time with ⟨timeRaw, timeLE, timeEq⟩
  rcases bits with ⟨bitsRaw, bitsLE, bitsEq⟩
  have solutionOrder := solution.1.advances.position_le
  have lengthOrder := Nat.le_trans length.consumes.advances.position_le solutionOrder
  have nonceOrder := Nat.le_trans nonce.1.advances.position_le lengthOrder
  have bitsOrder := Nat.le_trans bitsLE.1.advances.position_le nonceOrder
  have timeOrder := Nat.le_trans timeLE.1.advances.position_le bitsOrder
  have commitmentOrder := Nat.le_trans commitmentLE.1.advances.position_le timeOrder
  have merkleOrder := Nat.le_trans merkleLE.1.advances.position_le commitmentOrder
  have parentOrder := Nat.le_trans parentLE.1.advances.position_le merkleOrder
  obtain ⟨versionFrame, rest⟩ := frame.split versionLE.1.advances parentOrder
  obtain ⟨parentFrame, rest⟩ := rest.split parentLE.1.advances merkleOrder
  obtain ⟨merkleFrame, rest⟩ := rest.split merkleLE.1.advances commitmentOrder
  obtain ⟨commitmentFrame, rest⟩ := rest.split commitmentLE.1.advances timeOrder
  obtain ⟨timeFrame, rest⟩ := rest.split timeLE.1.advances bitsOrder
  obtain ⟨bitsFrame, rest⟩ := rest.split bitsLE.1.advances nonceOrder
  obtain ⟨nonceFrame, rest⟩ := rest.split nonce.1.advances lengthOrder
  obtain ⟨lengthFrame, solutionFrame⟩ := rest.split length.consumes.advances solutionOrder
  exact ⟨rfl, startEq.trans frame.start_eq.symm, stopEq, _, _, _, _, _, _, _, _,
    ⟨versionRaw, versionLE.replace_source versionFrame, versionEq⟩,
    ⟨parentRaw, parentLE.replace_source parentFrame, parentEq⟩,
    ⟨merkleRaw, merkleLE.replace_source merkleFrame, merkleEq⟩,
    ⟨commitmentRaw, commitmentLE.replace_source commitmentFrame, commitmentEq⟩,
    ⟨timeRaw, timeLE.replace_source timeFrame, timeEq⟩,
    ⟨bitsRaw, bitsLE.replace_source bitsFrame, bitsEq⟩,
    nonce.replace_source nonceFrame, length.replace_source lengthFrame,
    solution.replace_source solutionFrame⟩

/-- The nonce and solution lie within the header, with valid backing bounds. -/
theorem RawHeaderWireSpec.opaque_spans {cursor : Cursor} {view : View} {next : Cursor}
    (source : RawHeaderWireSpec cursor view next) :
    (view.nonce.ValidFor view.bytes ∧ view.nonce.Within view.span) ∧
      (view.solution.ValidFor view.bytes ∧ view.solution.Within view.span) := by
  rcases source.field_preservation with
    ⟨afterVersion, afterParent, afterMerkle, afterCommitment, afterTime, afterBits, afterNonce,
      afterLength, version, parent, merkle, commitment, time, bits, nonce, length, solution⟩
  rcases version with ⟨versionRaw, versionLE, versionEq⟩
  rcases parent with ⟨parentRaw, parentLE, parentEq⟩
  rcases merkle with ⟨merkleRaw, merkleLE, merkleEq⟩
  rcases commitment with ⟨commitmentRaw, commitmentLE, commitmentEq⟩
  rcases time with ⟨timeRaw, timeLE, timeEq⟩
  rcases bits with ⟨bitsRaw, bitsLE, bitsEq⟩
  have afterBitsBytes : afterBits.bytes = cursor.bytes :=
    bitsLE.1.bytes_eq.trans
      (timeLE.1.bytes_eq.trans
        (commitmentLE.1.bytes_eq.trans
          (merkleLE.1.bytes_eq.trans
            (parentLE.1.bytes_eq.trans versionLE.1.bytes_eq))))
  have afterLengthBytes : afterLength.bytes = cursor.bytes :=
    length.consumes.bytes_eq.trans (nonce.1.bytes_eq.trans afterBitsBytes)
  have afterNonceNext : afterNonce.position ≤ next.position :=
    Nat.le_trans length.consumes.advances.position_le solution.1.advances.position_le
  have toAfterBits : cursor.position ≤ afterBits.position :=
    Nat.le_trans versionLE.1.advances.position_le
      (Nat.le_trans parentLE.1.advances.position_le
        (Nat.le_trans merkleLE.1.advances.position_le
          (Nat.le_trans commitmentLE.1.advances.position_le
            (Nat.le_trans timeLE.1.advances.position_le bitsLE.1.advances.position_le))))
  have nonceLower : cursor.position ≤ view.nonce.start := by
    rw [nonce.2.1]
    exact toAfterBits
  have nonceUpper : view.nonce.stop ≤ next.position := by
    rw [nonce.2.2]
    exact afterNonceNext
  have toAfterLength : cursor.position ≤ afterLength.position :=
    Nat.le_trans toAfterBits
      (Nat.le_trans nonce.1.advances.position_le length.consumes.advances.position_le)
  have solutionLower : cursor.position ≤ view.solution.start := by
    rw [solution.2.1]
    exact toAfterLength
  have solutionUpper : view.solution.stop ≤ next.position := by
    rw [solution.2.2]
    exact Nat.le_refl _
  have nonceValid : view.nonce.ValidFor view.bytes := by
    have valid := bytesSpec_span_valid nonce
    rw [afterBitsBytes] at valid
    simpa [View.bytes, source.cursor_eq] using valid
  have solutionValid : view.solution.ValidFor view.bytes := by
    have valid := bytesSpec_span_valid solution
    rw [afterLengthBytes] at valid
    simpa [View.bytes, source.cursor_eq] using valid
  exact ⟨⟨nonceValid, ⟨source.start_eq.symm ▸ nonceLower, source.stop_eq.symm ▸ nonceUpper⟩⟩,
    ⟨solutionValid, ⟨source.start_eq.symm ▸ solutionLower, source.stop_eq.symm ▸ solutionUpper⟩⟩⟩

/-- Transport preserves materialized opaque nonce and solution bytes. -/
theorem RawHeaderWireSpec.materialize_replace_source
    {cursor : Cursor} {view : View} {next replacement : Cursor}
    (source : RawHeaderWireSpec cursor view next) (frame : cursor.Replacement next replacement) :
    ({ view with cursor := replacement } : View).materialize = view.materialize := by
  obtain ⟨⟨nonceValid, nonceWithin⟩, ⟨solutionValid, solutionWithin⟩⟩ := source.opaque_spans
  have extractEq (span : Span) (within : span.Within view.span)
      (oldValid : span.ValidFor view.bytes) :
      span.extract replacement.bytes = span.extract view.bytes := by
    have upper := source.stop_eq ▸ within.2
    have same : span.Agrees view.bytes replacement.bytes := by
      simpa [View.bytes, source.cursor_eq] using
        frame.agrees.subspan (inner := span) ⟨source.start_eq ▸ within.1, upper⟩
    exact ((Span.agrees_iff_extract_eq oldValid
      ⟨oldValid.1, Nat.le_trans upper (Nat.le_trans frame.fits frame.valid.2)⟩).mp same).symm
  unfold View.materialize
  congr 1
  · exact extractEq view.nonce nonceWithin nonceValid
  · exact extractEq view.solution solutionWithin solutionValid

/-- Prefix decoding depends only on the consumed header interval. -/
theorem decodePrefix_locality {cursor : Cursor} {view : View} {next replacement : Cursor}
    (decoded : decodePrefix cursor = .ok (view, next)) (frame : cursor.Replacement next replacement) :
    decodePrefix replacement = .ok ({ view with cursor := replacement },
      { replacement with position := next.position }) ∧
    ({ view with cursor := replacement } : View).materialize = view.materialize := by
  have source := (decodePrefix_view_iff cursor view next).mp decoded
  exact ⟨(decodePrefix_view_iff _ _ _).mpr (source.replace_source frame),
    source.materialize_replace_source frame⟩

/-- Restricting an agreeing replacement view to the consumed endpoint turns the
same header prefix into an exact decode without changing materialized fields. -/
theorem decodeExact_restrict_to_prefix {cursor : Cursor} {view : View} {next replacement : Cursor}
    (decoded : decodePrefix cursor = .ok (view, next)) (frame : cursor.Replacement next replacement) :
    let exactCursor := { replacement with limit := next.position }
    decodeExact exactCursor = .ok { view with cursor := exactCursor } ∧
      ({ view with cursor := exactCursor } : View).materialize = view.materialize := by
  let exactCursor := { replacement with limit := next.position }
  have source := (decodePrefix_view_iff cursor view next).mp decoded
  have advance := source.advances
  have exactValid : exactCursor.Valid := by
    constructor
    · rw [show exactCursor.position = replacement.position from rfl, frame.start_eq]
      exact advance.position_le
    · change next.position ≤ replacement.bytes.size
      exact Nat.le_trans frame.fits frame.valid.2
  have exactFrame : cursor.Replacement next exactCursor :=
    ⟨exactValid, frame.start_eq, Nat.le_refl _, frame.agrees⟩
  refine ⟨?_, source.materialize_replace_source exactFrame⟩
  apply (decodeExact_view_iff _ _).mpr
  simpa [exactCursor] using source.replace_source exactFrame

/-- A successful prefix with a proper suffix is rejected by exact header framing. -/
theorem decodeExact_rejects_trailing (cursor : Cursor) (view : View) (next : Cursor)
    (parsedPrefix : decodePrefix cursor = .ok (view, next))
    (trailing : next.position ≠ cursor.limit) :
    decodeExact cursor = .error .trailingBytes := by
  simp [decodeExact, parsedPrefix, trailing, throw, throwThe, MonadExceptOf.throw]

end Zcash.Header.Wire
