import Zcash.Encoding.Fields.LocalityProofs
import Zcash.Transaction.V1.Proofs

namespace Zcash.Transaction.V1

open Zcash.Encoding.Fields

/-- Preserve an input's fields and script coordinates in a replacement source. -/
theorem InputWireSpec.replace_source {cursor next replacement : Cursor} {input : InputView}
    (source : InputWireSpec cursor input next) (frame : cursor.Replacement next replacement) :
    InputWireSpec replacement input { replacement with position := next.position } := by
  rcases source with ⟨afterHash, afterIndex, afterScript, hash, index, script, sequence⟩
  rcases hash with ⟨hashRaw, hashLE, hashEq⟩
  rcases index with ⟨indexRaw, indexLE, indexEq⟩
  rcases sequence with ⟨sequenceRaw, sequenceLE, sequenceEq⟩
  have sequenceOrder := sequenceLE.1.advances.position_le
  have scriptOrder := Nat.le_trans script.advances.position_le sequenceOrder
  have indexOrder := Nat.le_trans indexLE.1.advances.position_le scriptOrder
  obtain ⟨hashFrame, rest⟩ := frame.split hashLE.1.advances indexOrder
  obtain ⟨indexFrame, rest⟩ := rest.split indexLE.1.advances scriptOrder
  obtain ⟨scriptFrame, sequenceFrame⟩ := rest.split script.advances sequenceOrder
  exact ⟨_, _, _, ⟨hashRaw, hashLE.replace_source hashFrame, hashEq⟩,
    ⟨indexRaw, indexLE.replace_source indexFrame, indexEq⟩, script.replace_source scriptFrame,
    ⟨sequenceRaw, sequenceLE.replace_source sequenceFrame, sequenceEq⟩⟩

/-- Preserve an output's signed value and script coordinates in a replacement source. -/
theorem OutputWireSpec.replace_source {cursor next replacement : Cursor} {output : OutputView}
    (source : OutputWireSpec cursor output next) (frame : cursor.Replacement next replacement) :
    OutputWireSpec replacement output { replacement with position := next.position } := by
  rcases source with ⟨afterValue, value, script⟩
  obtain ⟨valueFrame, scriptFrame⟩ := frame.split value.1.advances script.advances.position_le
  exact ⟨_, value.replace_source valueFrame, script.replace_source scriptFrame⟩

/-- Transport the complete independent V1 grammar at fixed coordinates. Only
the view's source cursor changes; values, ordered elements, and spans do not. -/
theorem ViewWireSpec.replace_source {cursor next replacement : Cursor} {view : View}
    (source : ViewWireSpec cursor view next) (frame : cursor.Replacement next replacement) :
    ViewWireSpec replacement { view with cursor := replacement }
      { replacement with position := next.position } := by
  rcases source with ⟨_, start, stop, afterVersion, afterInputs, afterOutputs,
    version, selected, inputs, outputs, lockTime⟩
  rcases lockTime with ⟨lockTimeRaw, lockTimeLE, lockTimeEq⟩
  have inputAdvance := inputs.advances inputWireMinimum
  have outputAdvance := outputs.advances outputWireMinimum
  have lockTimeOrder := lockTimeLE.1.advances.position_le
  have outputOrder := Nat.le_trans outputAdvance.position_le lockTimeOrder
  have inputOrder := Nat.le_trans inputAdvance.position_le outputOrder
  obtain ⟨versionFrame, rest⟩ := frame.split version.1.1.advances inputOrder
  obtain ⟨inputFrame, rest⟩ := rest.split inputAdvance outputOrder
  obtain ⟨outputFrame, lockTimeFrame⟩ := rest.split outputAdvance lockTimeOrder
  exact ⟨rfl, start.trans frame.start_eq.symm, stop, _, _, _,
    ⟨version.1.replace_source versionFrame, version.2⟩, selected,
    inputs.replace_source inputWireMinimum InputWireSpec.replace_source inputFrame,
    outputs.replace_source outputWireMinimum OutputWireSpec.replace_source outputFrame,
    ⟨lockTimeRaw, lockTimeLE.replace_source lockTimeFrame, lockTimeEq⟩⟩

/-- Transport preserves the materialized value, including all opaque script bytes. -/
theorem ViewWireSpec.materialize_replace_source {cursor next replacement : Cursor} {view : View}
    (source : ViewWireSpec cursor view next) (frame : cursor.Replacement next replacement) :
    ({ view with cursor := replacement } : View).materialize = view.materialize := by
  have within := source.scriptSpansWithin
  have valid := source.scriptSpansValid
  have extractEq (span : Span) (contained : SpanWithin view.span span)
      (oldValid : span.ValidFor view.bytes) : span.extract replacement.bytes = span.extract view.bytes := by
    have lower : cursor.position ≤ span.start := source.2.1 ▸ contained.1
    have upper : span.stop ≤ next.position := source.2.2.1 ▸ contained.2
    have same : span.Agrees view.bytes replacement.bytes := by
      simpa only [View.bytes, source.1] using frame.agrees.subspan ⟨lower, upper⟩
    exact ((Span.agrees_iff_extract_eq oldValid
      ⟨oldValid.1, Nat.le_trans upper (Nat.le_trans frame.fits frame.valid.2)⟩).mp same).symm
  unfold View.materialize
  congr 1
  · apply List.map_congr_left
    intro input member
    exact congrArg (fun script => (⟨input.previousOutput, script, input.sequence⟩ : Input))
      (extractEq input.scriptSig (within.1 input member) (valid.1 input member))
  · apply List.map_congr_left
    intro output member
    exact congrArg (fun script => (⟨output.value, script⟩ : Output))
      (extractEq output.scriptPubKey (within.2 output member) (valid.2 output member))

/-- Prefix decoding depends only on the consumed interval, at fixed coordinates.
The replacement receives its own default budget, which is adequate by grammar
completeness and the 41/9-byte element minima. -/
theorem decodePrefix_locality {cursor next replacement : Cursor} {view : View}
    (decoded : decodePrefix cursor = .ok (view, next)) (frame : cursor.Replacement next replacement) :
    decodePrefix replacement = .ok ({ view with cursor := replacement },
      { replacement with position := next.position }) ∧
    ({ view with cursor := replacement } : View).materialize = view.materialize := by
  have source := (decodePrefix_view_iff cursor view next).mp decoded
  exact ⟨decodePrefix_complete _ _ _ (source.replace_source frame),
    source.materialize_replace_source frame⟩

private theorem ViewWireSpec.interval_bounds {cursor next : Cursor} {view : View}
    (source : ViewWireSpec cursor view next) :
    cursor.Valid ∧ cursor.position ≤ next.position ∧ next.position ≤ cursor.limit := by
  rcases source.field_preservation with ⟨_, _, _, version, _, inputs, outputs, raw, lockTime, _⟩
  have ordered := Nat.le_trans version.1.1.advances.position_le
    (Nat.le_trans (inputs.advances inputWireMinimum).position_le
      (Nat.le_trans (outputs.advances outputWireMinimum).position_le lockTime.1.advances.position_le))
  have limitEq : next.limit = cursor.limit := by
    rw [← source.next_eq]
    simp only [View.next, source.1]
  exact ⟨version.1.1.1, ordered, limitEq ▸ lockTime.1.valid.1⟩

/-- Replacing only the bytes before the start requires a prefix of the same size. -/
theorem decodePrefix_replace_before {cursor next : Cursor} {view : View}
    (decoded : decodePrefix cursor = .ok (view, next)) (before : ByteArray)
    (sameSize : before.size = cursor.position) :
    let replacement := { cursor with bytes := before ++ cursor.bytes.extract cursor.position cursor.bytes.size }
    decodePrefix replacement = .ok ({ view with cursor := replacement },
      { replacement with position := next.position }) ∧
    ({ view with cursor := replacement } : View).materialize = view.materialize := by
  let replacement := { cursor with bytes := before ++ cursor.bytes.extract cursor.position cursor.bytes.size }
  rcases ((decodePrefix_view_iff cursor view next).mp decoded).interval_bounds with ⟨valid, _, fits⟩
  have startBound := Nat.le_trans valid.1 valid.2
  have sizeEq : replacement.bytes.size = cursor.bytes.size := by
    simp only [replacement, ByteArray.size_append, ByteArray.size_extract, Nat.min_self, sameSize]
    omega
  have preserved : (⟨cursor.position, cursor.bytes.size⟩ : Span).Agrees cursor.bytes replacement.bytes := by
    apply (Span.agrees_iff_extract_eq ⟨startBound, Nat.le_refl _⟩ ⟨startBound, ?_⟩).2
    · symm
      exact ByteArray.extract_append_eq_right sameSize.symm
        (by simpa only [replacement, ByteArray.size_append] using sizeEq.symm)
    · rw [sizeEq]
      exact Nat.le_refl _
  exact decodePrefix_locality decoded
    ⟨⟨valid.1, sizeEq.symm ▸ valid.2⟩, rfl, fits,
      preserved.subspan ⟨Nat.le_refl _, Nat.le_trans fits valid.2⟩⟩

/-- The consumed prefix can be followed by arbitrary new suffix bytes. The
returned cursor owns the new enclosing view and starts where the suffix begins. -/
theorem decodePrefix_replace_suffix {cursor next : Cursor} {view : View}
    (decoded : decodePrefix cursor = .ok (view, next)) (suffix : ByteArray) :
    let bytes := cursor.bytes.extract 0 next.position ++ suffix
    let replacement : Cursor := ⟨bytes, cursor.position, bytes.size⟩
    decodePrefix replacement = .ok ({ view with cursor := replacement },
      { replacement with position := next.position }) ∧
    ({ view with cursor := replacement } : View).materialize = view.materialize := by
  let before := cursor.bytes.extract 0 next.position
  let replacement : Cursor := ⟨before ++ suffix, cursor.position, (before ++ suffix).size⟩
  rcases ((decodePrefix_view_iff cursor view next).mp decoded).interval_bounds with ⟨valid, ordered, fits⟩
  have endBound := Nat.le_trans fits valid.2
  have beforeSize : before.size = next.position := by
    simp only [before, ByteArray.size_extract, Nat.min_eq_left endBound, Nat.sub_zero]
  have endFits : next.position ≤ replacement.limit := by
    simp only [replacement, ByteArray.size_append, beforeSize, Nat.le_add_right]
  have preserved : (⟨0, next.position⟩ : Span).Agrees cursor.bytes replacement.bytes :=
    (Span.agrees_iff_extract_eq ⟨Nat.zero_le _, endBound⟩ ⟨Nat.zero_le _, endFits⟩).2
      (ByteArray.extract_append_eq_left beforeSize.symm).symm
  exact decodePrefix_locality decoded
    ⟨⟨Nat.le_trans ordered endFits, Nat.le_refl _⟩, rfl, endFits,
      preserved.subspan ⟨Nat.zero_le _, Nat.le_refl _⟩⟩

/-- Cutting the replacement limit to the consumed endpoint makes the same
transaction an exact decode, with unchanged materialized fields. -/
theorem decodeExact_restrict_to_prefix {cursor next replacement : Cursor} {view : View}
    (decoded : decodePrefix cursor = .ok (view, next)) (frame : cursor.Replacement next replacement) :
    let exactCursor := { replacement with limit := next.position }
    decodeExact exactCursor = .ok { view with cursor := exactCursor } ∧
    ({ view with cursor := exactCursor } : View).materialize = view.materialize := by
  let exactCursor := { replacement with limit := next.position }
  have source := (decodePrefix_view_iff cursor view next).mp decoded
  have newFrame : cursor.Replacement next exactCursor :=
    ⟨⟨frame.start_eq.symm ▸ source.interval_bounds.2.1, Nat.le_trans frame.fits frame.valid.2⟩,
      frame.start_eq, Nat.le_refl _, frame.agrees⟩
  exact ⟨(decodeExact_view_iff _ _).mpr (source.replace_source newFrame),
    source.materialize_replace_source newFrame⟩

/-- A replacement view extending beyond the transaction preserves prefix
parsing, but exact framing rejects its proper trailing suffix. -/
theorem decodePrefix_locality_with_trailing {cursor next replacement : Cursor} {view : View}
    (decoded : decodePrefix cursor = .ok (view, next)) (frame : cursor.Replacement next replacement)
    (trailing : next.position < replacement.limit) :
    decodePrefix replacement = .ok ({ view with cursor := replacement },
      { replacement with position := next.position }) ∧
    ({ view with cursor := replacement } : View).materialize = view.materialize ∧
    decodeExact replacement = .error (.malformed .trailingBytes) := by
  obtain ⟨samePrefix, sameValue⟩ := decodePrefix_locality decoded frame
  exact ⟨samePrefix, sameValue, decodeExact_rejects_trailing _ _ _ samePrefix (Nat.ne_of_lt trailing)⟩

end Zcash.Transaction.V1
