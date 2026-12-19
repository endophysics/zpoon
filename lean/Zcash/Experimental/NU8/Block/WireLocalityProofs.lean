module

public import Zcash.Experimental.NU8.Block.WireProofs
public import Zcash.Block.Framing.LocalityProofs
import Zcash.Transaction.Supported.LocalityProofs
import Zcash.Transaction.V7.Envelope.LocalityProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Block.Wire

open Zcash.Encoding.Fields
open Zcash.Transaction

private theorem transport {c n d : Cursor} {tx : Tx} (source : TxSpec c tx n)
    (frame : c.Replacement n d) :
    TxSpec d (tx.replaceSource d.bytes d.limit) {d with position := n.position} ∧
      (tx.replaceSource d.bytes d.limit).materialize = tx.materialize := by
  cases tx with
  | old v =>
      have eq : {v.cursor with bytes := d.bytes, limit := d.limit} = d := by
        rw [source.cursor_eq]
        have start := frame.start_eq
        cases c; cases d; simp_all
      constructor
      · simpa [TxSpec, Tx.replaceSource, Supported.View.replaceSource, eq] using source.replace_source frame
      · simpa [Tx.replaceSource, Tx.materialize, Supported.View.replaceSource, eq] using
          congrArg TxValue.old (source.materialize_replace_source frame)
  | v7 v =>
      have eq : {v.cursor with bytes := d.bytes, limit := d.limit} = d := by
        rw [source.1]
        have start := frame.start_eq
        cases c; cases d; simp_all
      constructor
      · simpa [TxSpec, Tx.replaceSource, eq] using source.replace_source frame
      · simpa [Tx.replaceSource, Tx.materialize, eq] using
          congrArg TxValue.v7 (source.materialize_replace_source frame)

theorem TxSpec.v7_restrict_exact {c n : Cursor} {v : V7.Envelope.View}
    (source : TxSpec c (.v7 v) n) :
    let exactCursor := (Tx.v7 v).source
    V7.Envelope.ViewWireSpec exactCursor {v with cursor := exactCursor}
      {exactCursor with position := exactCursor.limit} := by
  have advance := source.advances
  have frame : c.Replacement n {c with limit := n.position} :=
    ⟨⟨advance.position_le, Nat.le_trans advance.2.2.2.2 advance.1.2⟩,
      rfl, Nat.le_refl _, fun _ _ _ => rfl⟩
  have restricted := source.replace_source frame
  simpa [Tx.source, Tx.cursor, Tx.span, V7.Envelope.View.span, source.1, source.2.1]
    using restricted

def View.replaceSource (replacement : Cursor) (view : View) : View :=
  Zcash.Block.Framing.View.replaceSource Tx.replaceSource replacement view

theorem ViewWireSpec.replace_source {c n d : Cursor} {v : View}
    (source : ViewWireSpec c v n) (frame : c.Replacement n d) :
    ViewWireSpec d (v.replaceSource d) {d with position := n.position} ∧
      (v.replaceSource d).materialize = v.materialize :=
  Zcash.Block.Framing.WireSpec.replace_source source txMinimum Tx.replaceSource Tx.materialize
    (fun s f => transport s f) frame

theorem decodePrefix_locality {c n d : Cursor} {v : View}
    (parsed : decodePrefix c = .ok (v, n)) (frame : c.Replacement n d) :
    decodePrefix d = .ok (v.replaceSource d, {d with position := n.position}) ∧
      (v.replaceSource d).materialize = v.materialize := by
  obtain ⟨wire, same⟩ := (decodePrefix_view_iff _ _ _).1 parsed |>.replace_source frame
  exact ⟨(decodePrefix_view_iff _ _ _).2 wire, same⟩

theorem decodeExact_locality {c d : Cursor} {v : View}
    (parsed : decodeExact c = .ok v)
    (frame : c.Replacement {c with position := c.limit} d)
    (sameLimit : d.limit = c.limit) :
    decodeExact d = .ok (v.replaceSource d) ∧ (v.replaceSource d).materialize = v.materialize := by
  obtain ⟨wire, same⟩ := ((decodeExact_view_iff _ _).1 parsed).replace_source frame
  refine ⟨(decodeExact_view_iff _ _).2 ?_, same⟩
  simpa [sameLimit] using wire

end Zcash.Experimental.NU8.Block.Wire
