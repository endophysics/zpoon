module

public import Zcash.Transaction.V5.LocalityProofs
public import Zcash.Transaction.V6.ValueReadbackProofs

@[expose] public section

namespace Zcash.Transaction.V6

open Zcash.Encoding.Fields Zcash.Encoding.Words Zcash.Pools

/-- Transport the front and independent Ironwood source relations through an
agreeing replacement of the complete consumed interval. -/
theorem ViewWireSpec.replace_source {cursor next replacement : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) (frame : cursor.Replacement next replacement) :
    ViewWireSpec replacement (view.replaceSource replacement)
      { replacement with position := next.position } := by
  obtain ⟨middle, front, selected, ironwood, stop⟩ := wire.2.2
  obtain ⟨frontFrame, ironwoodFrame⟩ := frame.split front.advances ironwood.advances.position_le
  have movedFront := front.replace_source frontFrame
  have movedIronwood := ironwood.replace_source ironwoodFrame
  refine ⟨rfl, movedFront.start_eq, ⟨{ replacement with position := middle.position }, ?_, selected,
    ?_, stop⟩⟩
  · simpa only [View.replaceSource] using movedFront
  · simpa [View.replaceSource] using movedIronwood

/-- Materialization is independent of bytes outside the V6 consumed interval. -/
theorem ViewWireSpec.materialize_replace_source {cursor next replacement : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) (frame : cursor.Replacement next replacement) :
    (view.replaceSource replacement).materialize = view.materialize := by
  have moved := wire.replace_source frame
  have original := wire.encode_original
  have reconstructed := moved.encode_original
  have valid : view.span.ValidFor cursor.bytes := by
    unfold Span.ValidFor
    change view.common.span.start ≤ view.stop ∧ view.stop ≤ cursor.bytes.size
    have startEq : view.common.span.start = cursor.position := wire.start_eq
    have stopEq : view.stop = next.position := wire.stop_eq
    rw [startEq, stopEq]
    exact ⟨wire.advances.position_le, Nat.le_trans wire.advances.2.2.2.2 wire.advances.1.2⟩
  have equal := frame.extract_eq valid (Nat.le_of_eq wire.start_eq.symm) (Nat.le_of_eq wire.stop_eq)
  change encode (view.replaceSource replacement).materialize = some (view.span.extract replacement.bytes)
    at reconstructed
  rw [equal, ← wire.cursor_eq] at reconstructed
  exact encode_injective_on_success reconstructed original

/-- Restrict a successful prefix source to its own endpoint without reparsing. -/
theorem ViewWireSpec.restrict_exact {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) :
    let restricted := { cursor with limit := next.position }
    ViewWireSpec restricted (view.replaceSource restricted)
      { restricted with position := restricted.limit } := by
  apply wire.replace_source
  exact ⟨⟨wire.advances.position_le, Nat.le_trans wire.advances.2.2.2.2 wire.advances.1.2⟩,
    rfl, Nat.le_refl _, fun _ _ _ => rfl⟩

theorem decodePrefix_locality {cursor next replacement : Cursor} {view : View}
    (decoded : decodePrefix cursor = .ok (view, next)) (frame : cursor.Replacement next replacement) :
    decodePrefix replacement = .ok (view.replaceSource replacement,
      { replacement with position := next.position }) ∧
      (view.replaceSource replacement).materialize = view.materialize := by
  have wire := (decodePrefix_view_iff _ _ _).mp decoded
  exact ⟨(decodePrefix_view_iff _ _ _).mpr (wire.replace_source frame),
    wire.materialize_replace_source frame⟩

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

end Zcash.Transaction.V6
