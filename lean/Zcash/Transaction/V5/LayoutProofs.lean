module

public import Zcash.Block.Framing.Spec
public import Zcash.Transaction.V5.Proofs

@[expose] public section

namespace Zcash.Transaction.V5

open Zcash.Encoding.Fields Zcash.Encoding.Words Zcash.Pools
open Zcash.Block.Framing (Covers)

/-- The selected word, group, branch, lock, and expiry occupy five distinct
little-endian fields in the original backing array, at the retained coordinates. -/
theorem ViewWireSpec.word_readback {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) :
    view.version.original.toNat = littleEndianValue cursor.bytes view.versionSpan.start 4 ∧
    view.groupId.toNat = littleEndianValue cursor.bytes view.groupSpan.start 4 ∧
    view.branchId.toNat = littleEndianValue cursor.bytes view.branchSpan.start 4 ∧
    view.lockTime.toNat = littleEndianValue cursor.bytes view.lockSpan.start 4 ∧
    view.expiryHeight.toNat = littleEndianValue cursor.bytes view.expirySpan.start 4 := by
  obtain ⟨_, start, _, afterEnvelope, envelope, _, body⟩ := wire
  have group := envelope.group_binding (group := view.groupId) rfl
  have groupEnd := group.2.1
  have groupValue := group.2.2
  obtain ⟨_, _, _, _, _, _, branch, lock, expiry, _, _, _, _⟩ := body
  obtain ⟨_, version⟩ := envelope.version_binding
  have envBytes := envelope.advances.2.1
  have branchBytes := (wordConsumes branch).bytes_eq.trans envBytes
  have lockBytes := (wordConsumes lock).bytes_eq.trans branchBytes
  have branchEnd := (wordConsumes branch).position_eq
  have lockEnd := (wordConsumes lock).position_eq
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [View.versionSpan, start] using version.1.2
  · simpa only [View.groupSpan, start] using groupValue
  · simpa only [View.branchSpan, start, envBytes, groupEnd] using branch.source_value
  · simpa only [View.lockSpan, start, branchBytes, branchEnd, groupEnd, Nat.add_assoc] using lock.source_value
  · simpa only [View.expirySpan, start, lockBytes, lockEnd, branchEnd, groupEnd, Nat.add_assoc] using expiry.source_value

/-- The five words, counted transparent vectors, Sapling, and Orchard are adjacent
and partition the consumed interval. The pool relations partition their own tails. -/
theorem ViewWireSpec.coverage {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) :
    ∃ afterExpiry afterInputs afterOutputs : Nat,
      afterExpiry = view.expirySpan.stop ∧
      Covers view.span.start
        [view.versionSpan, view.groupSpan, view.branchSpan, view.lockSpan, view.expirySpan,
         ⟨afterExpiry, afterInputs⟩, ⟨afterInputs, afterOutputs⟩,
         view.sapling.span, view.orchard.span] view.span.stop ∧
      view.span.ValidFor cursor.bytes := by
  have total := wire.advances
  obtain ⟨_, start, stop, afterEnvelope, envelope, _, body⟩ := wire
  have envelopeEnd : afterEnvelope.position = cursor.position + 8 :=
    (envelope.group_binding (group := view.groupId) rfl).2.1
  obtain ⟨_, _, ae, ai, ao, sa, branch, lock, expiry, inputs, outputs, sapling, orchard⟩ := body
  have eb := (wordConsumes branch).position_eq
  have el := (wordConsumes lock).position_eq
  have ee := (wordConsumes expiry).position_eq
  have ie := inputs.count_advances Transparent.Wire.inputWireMinimum
  have oe := outputs.count_advances Transparent.Wire.outputWireMinimum
  have se := sapling.advances.2.2.2.1
  have je := orchard.advances.2.2.2.1
  have saplingSpan : view.sapling.span = ⟨ao.position, sa.position⟩ := by
    change (⟨view.sapling.span.start, view.sapling.span.stop⟩ : Span) = _
    rw [sapling.1, sapling.2.1]
  have orchardSpan : view.orchard.span = ⟨sa.position, view.span.stop⟩ := by
    change (⟨view.orchard.span.start, view.orchard.span.stop⟩ : Span) = _
    rw [orchard.1, orchard.2.1, stop]
  have eq : ae.position = view.expirySpan.stop := by
    change ae.position = view.span.start + 20
    omega
  refine ⟨ae.position, ai.position, ao.position, eq, ?_, ?_⟩
  · refine Covers.cons (span := view.versionSpan) (by change view.span.start < view.span.start + 4; omega) ?_
    refine Covers.cons (span := view.groupSpan)
      (by change view.span.start + 4 < view.span.start + 8; omega) ?_
    refine Covers.cons (span := view.branchSpan)
      (by change view.span.start + 8 < view.span.start + 12; omega) ?_
    refine Covers.cons (span := view.lockSpan)
      (by change view.span.start + 12 < view.span.start + 16; omega) ?_
    refine Covers.cons (span := view.expirySpan)
      (by change view.span.start + 16 < view.span.start + 20; omega) ?_
    rw [← eq, saplingSpan, orchardSpan]
    refine Covers.cons (span := ⟨ae.position, ai.position⟩) ie ?_
    refine Covers.cons (span := ⟨ai.position, ao.position⟩) oe ?_
    refine Covers.cons (span := ⟨ao.position, sa.position⟩)
      (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) se) ?_
    exact Covers.cons (span := ⟨sa.position, view.span.stop⟩) (stop.symm ▸ je) (.nil _)
  · change view.span.start ≤ view.span.stop ∧ view.span.stop ≤ cursor.bytes.size
    rw [start, stop]
    exact ⟨total.position_le, Nat.le_trans total.2.2.2.2 total.1.2⟩

/-- The transparent input at an actual source index has its complete grammar
inside the original transaction, including its outpoint, script and sequence. -/
theorem ViewWireSpec.transparent_input_at {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) {index : Nat} {item : Transparent.Wire.InputView}
    (present : view.inputs[index]? = some item) :
    ∃ first last, Transparent.Wire.InputWireSpec first item last ∧ first.bytes = cursor.bytes ∧
      first.limit = cursor.limit ∧ (⟨first.position, last.position⟩ : Span).Within view.span := by
  obtain ⟨_, start, stop, _, envelope, _, body⟩ := wire
  obtain ⟨_, _, _, _, _, _, b, l, e, i, o, s, j⟩ := body
  obtain ⟨first, last, source, bytes, limit, lo, hi⟩ := i.at_index Transparent.Wire.inputWireMinimum present
  have h := envelope.advances
  have bb := (wordConsumes b).advances
  have ll := (wordConsumes l).advances
  have ee := (wordConsumes e).advances
  have oo := o.advances Transparent.Wire.outputWireMinimum
  have ss := s.advances
  have jj := j.advances
  refine ⟨first, last, source, bytes.trans (ee.2.1.trans (ll.2.1.trans (bb.2.1.trans h.2.1))),
    limit.trans (ee.2.2.1.trans (ll.2.2.1.trans (bb.2.2.1.trans h.2.2.1))), ?_⟩
  change view.span.start ≤ first.position ∧ last.position ≤ view.span.stop
  rw [start, stop]
  exact ⟨Nat.le_trans h.position_le (Nat.le_trans bb.position_le
      (Nat.le_trans ll.position_le (Nat.le_trans ee.position_le lo))),
    Nat.le_trans hi (Nat.le_trans oo.position_le (Nat.le_trans ss.position_le jj.position_le))⟩

/-- The transparent output at an actual source index includes its own signed
value and exact script span, without a MoneyRange assumption. -/
theorem ViewWireSpec.transparent_output_at {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) {index : Nat} {item : Transparent.Wire.OutputView}
    (present : view.outputs[index]? = some item) :
    ∃ first last, Transparent.Wire.OutputWireSpec first item last ∧ first.bytes = cursor.bytes ∧
      first.limit = cursor.limit ∧ (⟨first.position, last.position⟩ : Span).Within view.span := by
  obtain ⟨_, start, stop, _, envelope, _, body⟩ := wire
  obtain ⟨_, _, _, _, _, _, b, l, e, i, o, s, j⟩ := body
  obtain ⟨first, last, source, bytes, limit, lo, hi⟩ := o.at_index Transparent.Wire.outputWireMinimum present
  have h := envelope.advances
  have bb := (wordConsumes b).advances
  have ll := (wordConsumes l).advances
  have ee := (wordConsumes e).advances
  have ii := i.advances Transparent.Wire.inputWireMinimum
  have ss := s.advances
  have jj := j.advances
  refine ⟨first, last, source, bytes.trans (ii.2.1.trans (ee.2.1.trans (ll.2.1.trans (bb.2.1.trans h.2.1)))),
    limit.trans (ii.2.2.1.trans (ee.2.2.1.trans (ll.2.2.1.trans (bb.2.2.1.trans h.2.2.1)))), ?_⟩
  change view.span.start ≤ first.position ∧ last.position ≤ view.span.stop
  rw [start, stop]
  exact ⟨Nat.le_trans h.position_le (Nat.le_trans bb.position_le
      (Nat.le_trans ll.position_le (Nat.le_trans ee.position_le (Nat.le_trans ii.position_le lo)))),
    Nat.le_trans hi (Nat.le_trans ss.position_le jj.position_le)⟩

/-- The version-neutral physical front has the same original-word readback
guarantee as V5 itself.  Modern successors reuse this without inheriting the
V5 selection predicate. -/
theorem FrontWireSpec.word_readback {cursor next : Cursor} {view : View}
    (wire : FrontWireSpec cursor view next) :
    view.version.original.toNat = littleEndianValue cursor.bytes view.versionSpan.start 4 ∧
      view.groupId.toNat = littleEndianValue cursor.bytes view.groupSpan.start 4 ∧
        view.branchId.toNat = littleEndianValue cursor.bytes view.branchSpan.start 4 ∧
          view.lockTime.toNat = littleEndianValue cursor.bytes view.lockSpan.start 4 ∧
            view.expiryHeight.toNat = littleEndianValue cursor.bytes view.expirySpan.start 4 := by
  obtain ⟨_, start, _, afterEnvelope, envelope, body⟩ := wire
  have group := envelope.group_binding (group := view.groupId) rfl
  have groupEnd := group.2.1
  have groupValue := group.2.2
  obtain ⟨_, _, _, _, _, _, branch, lock, expiry, _, _, _, _⟩ := body
  obtain ⟨_, version⟩ := envelope.version_binding
  have envBytes := envelope.advances.2.1
  have branchBytes := (wordConsumes branch).bytes_eq.trans envBytes
  have lockBytes := (wordConsumes lock).bytes_eq.trans branchBytes
  have branchEnd := (wordConsumes branch).position_eq
  have lockEnd := (wordConsumes lock).position_eq
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [View.versionSpan, start] using version.1.2
  · simpa only [View.groupSpan, start] using groupValue
  · simpa only [View.branchSpan, start, envBytes, groupEnd] using branch.source_value
  · simpa only [View.lockSpan, start, branchBytes, branchEnd, groupEnd, Nat.add_assoc] using lock.source_value
  · simpa only [View.expirySpan, start, lockBytes, lockEnd, branchEnd, groupEnd, Nat.add_assoc] using expiry.source_value

/-- An actual transparent input lookup in a neutral front remains bounded by
that physical front, without presuming a V5 envelope selection. -/
theorem FrontWireSpec.transparent_input_at {cursor next : Cursor} {view : View}
    (wire : FrontWireSpec cursor view next) {index : Nat} {item : Transparent.Wire.InputView}
    (present : view.inputs[index]? = some item) :
    ∃ first last, Transparent.Wire.InputWireSpec first item last ∧ first.bytes = cursor.bytes ∧
      first.limit = cursor.limit ∧ (⟨first.position, last.position⟩ : Span).Within view.span := by
  obtain ⟨_, start, stop, _, envelope, body⟩ := wire
  obtain ⟨_, _, _, _, _, _, b, l, e, i, o, s, j⟩ := body
  obtain ⟨first, last, source, bytes, limit, lo, hi⟩ := i.at_index Transparent.Wire.inputWireMinimum present
  have h := envelope.advances
  have bb := (wordConsumes b).advances
  have ll := (wordConsumes l).advances
  have ee := (wordConsumes e).advances
  have oo := o.advances Transparent.Wire.outputWireMinimum
  have ss := s.advances
  have jj := j.advances
  refine ⟨first, last, source, bytes.trans (ee.2.1.trans (ll.2.1.trans (bb.2.1.trans h.2.1))),
    limit.trans (ee.2.2.1.trans (ll.2.2.1.trans (bb.2.2.1.trans h.2.2.1))), ?_⟩
  change view.span.start ≤ first.position ∧ last.position ≤ view.span.stop
  rw [start, stop]
  exact ⟨Nat.le_trans h.position_le (Nat.le_trans bb.position_le
      (Nat.le_trans ll.position_le (Nat.le_trans ee.position_le lo))),
    Nat.le_trans hi (Nat.le_trans oo.position_le (Nat.le_trans ss.position_le jj.position_le))⟩

/-- An actual transparent output lookup in a neutral front has its original
script extent without making it depend on V5-specific selection. -/
theorem FrontWireSpec.transparent_output_at {cursor next : Cursor} {view : View}
    (wire : FrontWireSpec cursor view next) {index : Nat} {item : Transparent.Wire.OutputView}
    (present : view.outputs[index]? = some item) :
    ∃ first last, Transparent.Wire.OutputWireSpec first item last ∧ first.bytes = cursor.bytes ∧
      first.limit = cursor.limit ∧ (⟨first.position, last.position⟩ : Span).Within view.span := by
  obtain ⟨_, start, stop, _, envelope, body⟩ := wire
  obtain ⟨_, _, _, _, _, _, b, l, e, i, o, s, j⟩ := body
  obtain ⟨first, last, source, bytes, limit, lo, hi⟩ := o.at_index Transparent.Wire.outputWireMinimum present
  have h := envelope.advances
  have bb := (wordConsumes b).advances
  have ll := (wordConsumes l).advances
  have ee := (wordConsumes e).advances
  have ii := i.advances Transparent.Wire.inputWireMinimum
  have ss := s.advances
  have jj := j.advances
  refine ⟨first, last, source, bytes.trans (ii.2.1.trans (ee.2.1.trans (ll.2.1.trans (bb.2.1.trans h.2.1)))),
    limit.trans (ii.2.2.1.trans (ee.2.2.1.trans (ll.2.2.1.trans (bb.2.2.1.trans h.2.2.1)))), ?_⟩
  change view.span.start ≤ first.position ∧ last.position ≤ view.span.stop
  rw [start, stop]
  exact ⟨Nat.le_trans h.position_le (Nat.le_trans bb.position_le
      (Nat.le_trans ll.position_le (Nat.le_trans ee.position_le (Nat.le_trans ii.position_le lo)))),
    Nat.le_trans hi (Nat.le_trans ss.position_le jj.position_le)⟩

/-- The neutral front exposes the physical Sapling source cursor for modern
successors without asserting V5 selection. -/
theorem FrontWireSpec.sapling_source {cursor next : Cursor} {view : View}
    (wire : FrontWireSpec cursor view next) :
    ∃ saplingStart saplingNext,
      Sapling.WireV5.ViewWireSpec saplingStart view.sapling saplingNext ∧
        saplingStart.bytes = cursor.bytes ∧ saplingStart.limit = cursor.limit := by
  obtain ⟨_, _, _, afterEnvelope, envelope, body⟩ := wire
  obtain ⟨afterBranch, afterLock, afterExpiry, afterInputs, afterOutputs, afterSapling,
    branch, lock, expiry, inputs, outputs, sapling, orchard⟩ := body
  have envelopeStep := envelope.advances
  have branchStep := (wordConsumes branch).advances
  have lockStep := (wordConsumes lock).advances
  have expiryStep := (wordConsumes expiry).advances
  have inputStep := inputs.advances Transparent.Wire.inputWireMinimum
  have outputStep := outputs.advances Transparent.Wire.outputWireMinimum
  exact ⟨afterOutputs, afterSapling, sapling,
    outputStep.2.1.trans (inputStep.2.1.trans (expiryStep.2.1.trans
      (lockStep.2.1.trans (branchStep.2.1.trans envelopeStep.2.1)))),
    outputStep.2.2.1.trans (inputStep.2.2.1.trans (expiryStep.2.2.1.trans
      (lockStep.2.2.1.trans (branchStep.2.2.1.trans envelopeStep.2.2.1))))⟩

/-- The neutral front exposes the original Orchard component independently of
any V5-only selector. -/
theorem FrontWireSpec.orchard_source {cursor next : Cursor} {view : View}
    (wire : FrontWireSpec cursor view next) :
    ∃ orchardStart,
      Orchard.WireV5.ViewWireSpec orchardStart view.orchard next ∧
        orchardStart.bytes = cursor.bytes ∧ orchardStart.limit = cursor.limit := by
  obtain ⟨_, _, _, afterEnvelope, envelope, body⟩ := wire
  obtain ⟨afterBranch, afterLock, afterExpiry, afterInputs, afterOutputs, afterSapling,
    branch, lock, expiry, inputs, outputs, sapling, orchard⟩ := body
  have envelopeStep := envelope.advances
  have branchStep := (wordConsumes branch).advances
  have lockStep := (wordConsumes lock).advances
  have expiryStep := (wordConsumes expiry).advances
  have inputStep := inputs.advances Transparent.Wire.inputWireMinimum
  have outputStep := outputs.advances Transparent.Wire.outputWireMinimum
  have saplingStep := sapling.advances
  exact ⟨afterSapling, orchard,
    saplingStep.2.1.trans (outputStep.2.1.trans
      (inputStep.2.1.trans (expiryStep.2.1.trans (lockStep.2.1.trans
        (branchStep.2.1.trans envelopeStep.2.1))))),
    saplingStep.2.2.1.trans (outputStep.2.2.1.trans
      (inputStep.2.2.1.trans (expiryStep.2.2.1.trans (lockStep.2.2.1.trans
        (branchStep.2.2.1.trans envelopeStep.2.2.1)))))⟩

end Zcash.Transaction.V5
