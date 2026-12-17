module

public import Zcash.Block.V1.Proofs
public import Zcash.Block.Framing.LocalityProofs

@[expose] public section

namespace Zcash.Block.V1

open Zcash.Encoding.Fields

private def rebaseTransaction (bytes : ByteArray) (limit : Nat) (tx : Transaction.V1.View) :
    Transaction.V1.View :=
  { tx with cursor := { tx.cursor with bytes, limit } }

/-- Keep every absolute field and span coordinate, but transfer them to the
replacement buffer and enclosing limit. -/
@[no_expose]
def View.replaceSource (view : View) (replacement : Cursor) : View :=
  Framing.View.replaceSource rebaseTransaction replacement view

variable {cursor next replacement : Cursor} {view : View}

/-- Source transport is independent of parsing; the matching view also has
identical materialized header and transaction values. -/
theorem ViewWireSpec.replace_source (wire : ViewWireSpec cursor view next)
    (frame : cursor.Replacement next replacement) :
    ViewWireSpec replacement (View.replaceSource view replacement)
      { replacement with position := next.position } ∧
      View.materialize (View.replaceSource view replacement) = View.materialize view := by
  apply Framing.WireSpec.replace_source wire Transaction.V1.elementMinimum rebaseTransaction
    Transaction.V1.View.materialize _ frame
  intro c n d tx source localTx
  have position : tx.cursor.position = d.position := by rw [show tx.cursor = c from source.1, localTx.start_eq]
  have eq : { tx.cursor with bytes := d.bytes, limit := d.limit } = d := by
    cases d
    simp_all
  simpa only [rebaseTransaction, eq] using
    And.intro (source.replace_source localTx) (source.materialize_replace_source localTx)

/-- Same-start agreement on the consumed block is sufficient for the default
parser; both returned cursors refer to the replacement buffer and limit. -/
theorem decodePrefix_locality (parsed : decodePrefix cursor = .ok (view, next))
    (frame : cursor.Replacement next replacement) :
    decodePrefix replacement = .ok (View.replaceSource view replacement,
      { replacement with position := next.position }) ∧
      View.materialize (View.replaceSource view replacement) = View.materialize view := by
  obtain ⟨wire, materialized⟩ := ((decodePrefix_view_iff _ _ _).1 parsed).replace_source frame
  exact ⟨(decodePrefix_view_iff _ _ _).2 wire, materialized⟩

/-- Cut an agreeing replacement to the prefix endpoint to make it an exact
block, without absorbing bytes from the following enclosing object. -/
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

/-- A proper suffix is outside the same prefix view and is rejected by exact parsing. -/
theorem decodePrefix_locality_with_trailing (parsed : decodePrefix cursor = .ok (view, next))
    (frame : cursor.Replacement next replacement) (trailing : next.position < replacement.limit) :
    decodePrefix replacement = .ok (View.replaceSource view replacement,
      { replacement with position := next.position }) ∧
      View.materialize (View.replaceSource view replacement) = View.materialize view ∧
      decodeExact replacement = .error (.malformed .trailingBytes) := by
  obtain ⟨samePrefix, equal⟩ := decodePrefix_locality parsed frame
  exact ⟨samePrefix, equal, decodeExact_rejects_trailing samePrefix trailing⟩

end Zcash.Block.V1
