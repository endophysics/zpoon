module

public import Zcash.Block.Framing.LocalityProofs
public import Zcash.Block.Supported.Proofs
public import Zcash.Transaction.Supported.LocalityProofs

@[expose] public section

namespace Zcash.Block.Supported

open Zcash.Encoding.Fields

/-- Transfer the complete block and every selected transaction to an agreeing
source without changing absolute coordinates. -/
def View.replaceSource (view : View) (replacement : Cursor) : View :=
  Framing.View.replaceSource (fun bytes limit tx =>
    Transaction.Supported.View.replaceSource tx bytes limit) replacement view

variable {cursor next replacement : Cursor} {view : View}

theorem ViewWireSpec.replace_source (wire : ViewWireSpec cursor view next)
    (frame : cursor.Replacement next replacement) :
    ViewWireSpec replacement (View.replaceSource view replacement)
      { replacement with position := next.position } ∧
      View.materialize (View.replaceSource view replacement) = View.materialize view := by
  apply Framing.WireSpec.replace_source wire Transaction.Supported.elementMinimum
    (fun bytes limit tx => Transaction.Supported.View.replaceSource tx bytes limit)
    Transaction.Supported.View.materialize _ frame
  intro c n destination tx source localTx
  have position : tx.cursor.position = destination.position := by
    rw [show tx.cursor = c from source.cursor_eq, localTx.start_eq]
  have cursorEq : { tx.cursor with bytes := destination.bytes, limit := destination.limit } = destination := by
    cases destination
    simp_all
  simpa only [Transaction.Supported.View.replaceSource, cursorEq] using
    And.intro (source.replace_source localTx) (source.materialize_replace_source localTx)

theorem decodePrefix_locality (parsed : decodePrefix cursor = .ok (view, next))
    (frame : cursor.Replacement next replacement) :
    decodePrefix replacement = .ok (View.replaceSource view replacement,
      { replacement with position := next.position }) ∧
      View.materialize (View.replaceSource view replacement) = View.materialize view := by
  obtain ⟨wire, materialized⟩ := ((decodePrefix_view_iff _ _ _).1 parsed).replace_source frame
  exact ⟨(decodePrefix_view_iff _ _ _).2 wire, materialized⟩

theorem decodeExact_restrict_to_prefix (parsed : decodePrefix cursor = .ok (view, next))
    (frame : cursor.Replacement next replacement) :
    let exactCursor := { replacement with limit := next.position }
    decodeExact exactCursor = .ok (View.replaceSource view exactCursor) ∧
      View.materialize (View.replaceSource view exactCursor) = View.materialize view := by
  have wire := (decodePrefix_view_iff _ _ _).1 parsed
  have ordered := wire.advances.position_le
  let exactCursor := { replacement with limit := next.position }
  have restricted : cursor.Replacement next exactCursor :=
    ⟨⟨frame.start_eq.symm ▸ ordered, Nat.le_trans frame.fits frame.valid.2⟩,
      frame.start_eq, Nat.le_refl _, frame.agrees⟩
  obtain ⟨newWire, materialized⟩ := wire.replace_source restricted
  exact ⟨(decodeExact_view_iff _ _).2 newWire, materialized⟩

theorem decodePrefix_locality_with_trailing (parsed : decodePrefix cursor = .ok (view, next))
    (frame : cursor.Replacement next replacement) (trailing : next.position < replacement.limit) :
    decodePrefix replacement = .ok (View.replaceSource view replacement,
      { replacement with position := next.position }) ∧
      View.materialize (View.replaceSource view replacement) = View.materialize view ∧
      decodeExact replacement = .error (.malformed .trailingBytes) := by
  obtain ⟨samePrefix, equal⟩ := decodePrefix_locality parsed frame
  exact ⟨samePrefix, equal, decodeExact_rejects_trailing samePrefix trailing⟩

end Zcash.Block.Supported
