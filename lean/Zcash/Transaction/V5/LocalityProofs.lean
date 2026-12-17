module

public import Zcash.Pools.Sapling.WireV5.LocalityProofs
public import Zcash.Transaction.Transparent.Wire.LocalityProofs
public import Zcash.Transaction.V5.ValueReadbackProofs

@[expose] public section

namespace Zcash.Transaction.V5

open Zcash.Encoding.Fields Zcash.Encoding.Words Zcash.Pools

/-- Transport the complete source derivation without changing any coordinates or scalar fields. -/
theorem ViewWireSpec.replace_source {cursor next replacement : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) (frame : cursor.Replacement next replacement) :
    ViewWireSpec replacement (view.replaceSource replacement)
      { replacement with position := next.position } := by
  obtain ⟨_, start, stop, afterEnvelope, envelope, selected, body⟩ := wire
  obtain ⟨ab, al, ae, ai, ao, sa, branch, lock, expiry, inputs, outputs, sapling, orchard⟩ := body
  have j := orchard.advances.position_le
  have s := Nat.le_trans sapling.advances.position_le j
  have o := Nat.le_trans (outputs.advances Transparent.Wire.outputWireMinimum).position_le s
  have i := Nat.le_trans (inputs.advances Transparent.Wire.inputWireMinimum).position_le o
  have e := Nat.le_trans (wordConsumes expiry).advances.position_le i
  have l := Nat.le_trans (wordConsumes lock).advances.position_le e
  have b := Nat.le_trans (wordConsumes branch).advances.position_le l
  obtain ⟨headFrame, rest⟩ := frame.split envelope.advances b
  obtain ⟨bf, rest⟩ := rest.split (wordConsumes branch).advances l
  obtain ⟨lf, rest⟩ := rest.split (wordConsumes lock).advances e
  obtain ⟨ef, rest⟩ := rest.split (wordConsumes expiry).advances i
  obtain ⟨inf, rest⟩ := rest.split (inputs.advances Transparent.Wire.inputWireMinimum) o
  obtain ⟨outf, rest⟩ := rest.split (outputs.advances Transparent.Wire.outputWireMinimum) s
  obtain ⟨sf, jf⟩ := rest.split sapling.advances j
  have headerMoved : Envelope.ViewWireSpec replacement
      ⟨⟨replacement.position, afterEnvelope.position⟩, ⟨view.version, some view.groupId⟩⟩
      { replacement with position := afterEnvelope.position } := by
    simpa only [frame.start_eq] using envelope.replace_source headFrame
  exact ⟨rfl, start.trans frame.start_eq.symm, stop, _, headerMoved, selected, ⟨_, _, _, _, _, _,
    branch.replace_source bf, lock.replace_source lf, expiry.replace_source ef,
    inputs.replace_source Transparent.Wire.inputWireMinimum
      Transparent.Wire.InputWireSpec.replace_source inf,
    outputs.replace_source Transparent.Wire.outputWireMinimum
      Transparent.Wire.OutputWireSpec.replace_source outf,
    sapling.replace_source sf, orchard.replace_source jf⟩⟩

/-- The version-neutral physical front transports without selecting a V5
envelope pair. -/
theorem FrontWireSpec.replace_source {cursor next replacement : Cursor} {view : View}
    (wire : FrontWireSpec cursor view next) (frame : cursor.Replacement next replacement) :
    FrontWireSpec replacement (view.replaceSource replacement)
      { replacement with position := next.position } := by
  obtain ⟨_, start, stop, afterEnvelope, envelope, body⟩ := wire
  obtain ⟨ab, al, ae, ai, ao, sa, branch, lock, expiry, inputs, outputs, sapling, orchard⟩ := body
  have j := orchard.advances.position_le
  have s := Nat.le_trans sapling.advances.position_le j
  have o := Nat.le_trans (outputs.advances Transparent.Wire.outputWireMinimum).position_le s
  have i := Nat.le_trans (inputs.advances Transparent.Wire.inputWireMinimum).position_le o
  have e := Nat.le_trans (wordConsumes expiry).advances.position_le i
  have l := Nat.le_trans (wordConsumes lock).advances.position_le e
  have b := Nat.le_trans (wordConsumes branch).advances.position_le l
  obtain ⟨headFrame, rest⟩ := frame.split envelope.advances b
  obtain ⟨bf, rest⟩ := rest.split (wordConsumes branch).advances l
  obtain ⟨lf, rest⟩ := rest.split (wordConsumes lock).advances e
  obtain ⟨ef, rest⟩ := rest.split (wordConsumes expiry).advances i
  obtain ⟨inf, rest⟩ := rest.split (inputs.advances Transparent.Wire.inputWireMinimum) o
  obtain ⟨outf, rest⟩ := rest.split (outputs.advances Transparent.Wire.outputWireMinimum) s
  obtain ⟨sf, jf⟩ := rest.split sapling.advances j
  have headerMoved : Envelope.ViewWireSpec replacement
      ⟨⟨replacement.position, afterEnvelope.position⟩, ⟨view.version, some view.groupId⟩⟩
      { replacement with position := afterEnvelope.position } := by
    simpa only [frame.start_eq] using envelope.replace_source headFrame
  exact ⟨rfl, start.trans frame.start_eq.symm, stop, _, headerMoved, ⟨_, _, _, _, _, _,
    branch.replace_source bf, lock.replace_source lf, expiry.replace_source ef,
    inputs.replace_source Transparent.Wire.inputWireMinimum
      Transparent.Wire.InputWireSpec.replace_source inf,
    outputs.replace_source Transparent.Wire.outputWireMinimum
      Transparent.Wire.OutputWireSpec.replace_source outf,
    sapling.replace_source sf, orchard.replace_source jf⟩⟩

/-- Under agreement only on the consumed interval the complete materialized value is unchanged. -/
theorem ViewWireSpec.materialize_replace_source {cursor next replacement : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) (frame : cursor.Replacement next replacement) :
    (view.replaceSource replacement).materialize = view.materialize := by
  have moved := wire.replace_source frame
  have original := wire.encode_original
  have reconstructed := moved.encode_original
  have valid : view.span.ValidFor cursor.bytes := by
    unfold Span.ValidFor
    rw [wire.start_eq, wire.stop_eq]
    exact ⟨wire.advances.position_le, Nat.le_trans wire.advances.2.2.2.2 wire.advances.1.2⟩
  have equal := frame.extract_eq valid (Nat.le_of_eq wire.start_eq.symm) (Nat.le_of_eq wire.stop_eq)
  change encode (view.replaceSource replacement).materialize = some (view.span.extract replacement.bytes)
    at reconstructed
  rw [equal, ← wire.cursor_eq] at reconstructed
  exact encode_injective_on_success reconstructed original

/-- Restrict the original backing array to the transaction's consumed end without reparsing. -/
theorem ViewWireSpec.restrict_exact {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) :
    let restricted := { cursor with limit := next.position }
    ViewWireSpec restricted (view.replaceSource restricted) { restricted with position := restricted.limit } := by
  apply wire.replace_source
  exact ⟨⟨wire.advances.position_le, Nat.le_trans wire.advances.2.2.2.2 wire.advances.1.2⟩,
    rfl, Nat.le_refl _, fun _ _ _ => rfl⟩

theorem decodePrefix_locality {cursor next replacement : Cursor} {view : View}
    (decoded : decodePrefix cursor = .ok (view, next)) (frame : cursor.Replacement next replacement) :
    decodePrefix replacement = .ok (view.replaceSource replacement,
      { replacement with position := next.position }) ∧
      (view.replaceSource replacement).materialize = view.materialize := by
  have wire := (decodePrefix_view_iff _ _ _).mp decoded
  exact ⟨(decodePrefix_view_iff _ _ _).mpr (wire.replace_source frame), wire.materialize_replace_source frame⟩

theorem decodeExact_restrict_to_prefix {cursor next replacement : Cursor} {view : View}
    (decoded : decodePrefix cursor = .ok (view, next)) (frame : cursor.Replacement next replacement) :
    let exactCursor := { replacement with limit := next.position }
    decodeExact exactCursor = .ok (view.replaceSource exactCursor) ∧
      (view.replaceSource exactCursor).materialize = view.materialize := by
  let exactCursor := { replacement with limit := next.position }
  have wire := (decodePrefix_view_iff _ _ _).mp decoded
  have exactFrame : cursor.Replacement next exactCursor :=
    ⟨⟨frame.start_eq.symm ▸ wire.advances.position_le, Nat.le_trans frame.fits frame.valid.2⟩,
      frame.start_eq, Nat.le_refl _, frame.agrees⟩
  exact ⟨(decodeExact_view_iff _ _).mpr (wire.replace_source exactFrame),
    wire.materialize_replace_source exactFrame⟩

theorem decodePrefix_locality_with_trailing {cursor next replacement : Cursor} {view : View}
    (decoded : decodePrefix cursor = .ok (view, next)) (frame : cursor.Replacement next replacement)
    (trailing : next.position < replacement.limit) :
    decodePrefix replacement = .ok (view.replaceSource replacement,
      { replacement with position := next.position }) ∧
      (view.replaceSource replacement).materialize = view.materialize ∧
      decodeExact replacement = .error (.malformed .trailingBytes) := by
  obtain ⟨parsed, same⟩ := decodePrefix_locality decoded frame
  exact ⟨parsed, same, decodeExact_rejects_trailing _ _ _ parsed (Nat.ne_of_lt trailing)⟩

end Zcash.Transaction.V5
