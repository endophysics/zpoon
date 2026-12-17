module

public import Zcash.Block.Legacy.Exec
public import Zcash.Block.Framing.Proofs
public import Zcash.Block.V1.Proofs
public import Zcash.Transaction.Legacy.Proofs

@[expose] public section

namespace Zcash.Block.Legacy

open Zcash.Encoding.Fields
abbrev Tx := Transaction.Legacy.View

private theorem positive : 0 < minimumTransactionBytes := by decide

private theorem transactionSpan : Framing.ElementSpan Transaction.Legacy.ViewWireSpec Transaction.Legacy.View.span :=
  fun h => ⟨h.start_eq, h.stop_eq⟩

variable {cursor next : Cursor} {view : View}

/-- Explicit budget adequacy is a count premise, separate from the grammar. -/
theorem decodePrefixWithBudget_iff (budget : Nat) (cursor : Cursor) (view : View) (next : Cursor) :
    decodePrefixWithBudget budget cursor = .ok (view, next) ↔
      ViewWireSpec cursor view next ∧ view.transactions.length ≤ budget :=
  Framing.decodePrefixWithBudget_iff budget _ Transaction.Legacy.decodePrefix_view_iff positive Transaction.Legacy.elementMinimum

theorem decodeExactWithBudget_iff (budget : Nat) (cursor : Cursor) (view : View) :
    decodeExactWithBudget budget cursor = .ok view ↔
      ViewWireSpec cursor view { cursor with position := cursor.limit } ∧
        view.transactions.length ≤ budget :=
  Framing.decodeExactWithBudget_view_iff budget _ Transaction.Legacy.decodePrefix_view_iff positive Transaction.Legacy.elementMinimum

/-- The default budget is derived from the positive legacy wire minimum. -/
theorem decodePrefix_view_iff (cursor : Cursor) (view : View) (next : Cursor) :
    decodePrefix cursor = .ok (view, next) ↔ ViewWireSpec cursor view next :=
  Framing.decodePrefix_view_iff _ Transaction.Legacy.decodePrefix_view_iff positive Transaction.Legacy.elementMinimum

theorem decodeExact_view_iff (cursor : Cursor) (view : View) :
    decodeExact cursor = .ok view ↔ ViewWireSpec cursor view { cursor with position := cursor.limit } :=
  Framing.decodeExact_view_iff _ Transaction.Legacy.decodePrefix_view_iff positive Transaction.Legacy.elementMinimum

theorem ViewWireSpec.advances (wire : ViewWireSpec cursor view next) : cursor.AdvancesAtLeast next 141 :=
  Framing.WireSpec.advances wire Transaction.Legacy.elementMinimum

theorem ViewWireSpec.next_eq (wire : ViewWireSpec cursor view next) : view.next = next :=
  Framing.WireSpec.next_eq wire Transaction.Legacy.elementMinimum

/-- The fixed source cursor determines the complete block view and endpoint. -/
theorem viewWireSpec_unique {other : View} {otherNext : Cursor}
    (first : ViewWireSpec cursor view next) (second : ViewWireSpec cursor other otherNext) :
    view = other ∧ next = otherNext := by
  have h1 := (decodePrefix_view_iff _ _ _).2 first
  have h2 := (decodePrefix_view_iff _ _ _).2 second
  exact Prod.mk.inj (Except.ok.inj (h1.symm.trans h2))

/-- The canonical count is exactly the number of indexed source transactions. -/
theorem ViewWireSpec.count (wire : ViewWireSpec cursor view next) :
    CompactSize64Spec { cursor with position := view.countSpan.start }
      view.transactions.length { cursor with position := view.countSpan.stop } :=
  Framing.WireSpec.count wire

/-- The header, count, and ordered original transaction spans cover the block
without omitting or overlapping any consumed bytes. -/
theorem ViewWireSpec.coverage (wire : ViewWireSpec cursor view next) :
    Framing.Covers view.span.start
      (view.header.span :: view.countSpan :: view.transactions.map Transaction.Legacy.View.span)
      view.span.stop :=
  Framing.WireSpec.coverage wire Transaction.Legacy.View.span transactionSpan positive Transaction.Legacy.elementMinimum

/-- Looking up an index supplies its independently framed legacy view with the
original backing array and cursor limit. No native extent is used. -/
theorem ViewWireSpec.transaction_at (wire : ViewWireSpec cursor view next)
    {index : Nat} {tx : Tx} (member : view.transactions[index]? = some tx) :
    Transaction.Legacy.ViewWireSpec tx.cursor tx tx.next ∧
      tx.cursor.bytes = cursor.bytes ∧ tx.cursor.limit = cursor.limit ∧ tx.span.Within view.span := by
  obtain ⟨first, last, txWire, bytes, limit, within⟩ :=
    Framing.WireSpec.transaction_at wire Transaction.Legacy.elementMinimum Transaction.Legacy.View.span transactionSpan member
  have c : tx.cursor = first := txWire.cursor_eq
  have n := txWire.next_eq
  exact ⟨by simpa only [c, n] using txWire, by simpa only [c] using bytes,
    by simpa only [c] using limit, within⟩

/-- Distinct ordered indices are disjoint even for equal serialized values. -/
theorem ViewWireSpec.transactions_ordered (wire : ViewWireSpec cursor view next)
    {i j : Nat} {left right : Tx} (order : i < j)
    (earlier : view.transactions[i]? = some left) (later : view.transactions[j]? = some right) :
    left.span.stop ≤ right.span.start :=
  Framing.WireSpec.transactions_ordered wire _ transactionSpan positive Transaction.Legacy.elementMinimum
    order earlier later

/-- Relate exact decoded lookup to the independent occurrence relation for an
entire supplied payload. The matching source view and span are unique. -/
theorem occurs_iff_getElem? {raw : ByteArray} {index : Nat} {span : Span}
    (parsed : decodeExact ⟨raw, 0, raw.size⟩ = .ok view) :
    Occurs raw index span ↔ ∃ tx, view.transactions[index]? = some tx ∧ tx.span = span := by
  have source := (decodeExact_view_iff _ _).mp parsed
  exact Framing.occurs_iff_getElem? _ source (fun _ other => (viewWireSpec_unique source other).1)

theorem occurs_of_inRange {raw : ByteArray} {index : Nat}
    (parsed : decodeExact ⟨raw, 0, raw.size⟩ = .ok view) (inside : index < view.transactions.length) :
    Occurs raw index (view.transactions[index]'inside).span :=
  (occurs_iff_getElem? parsed).2 ⟨view.transactions[index]'inside,
    List.getElem?_eq_getElem inside, rfl⟩

theorem not_occurs_of_outOfRange {raw : ByteArray} {index : Nat} {span : Span}
    (parsed : decodeExact ⟨raw, 0, raw.size⟩ = .ok view) (outside : view.transactions.length ≤ index) :
    ¬ Occurs raw index span := by
  rintro occurs
  obtain ⟨tx, member, _⟩ := (occurs_iff_getElem? parsed).1 occurs
  rw [List.getElem?_eq_none_iff.mpr outside] at member
  contradiction

theorem occurs_unique {raw : ByteArray} {index : Nat} {left right : Span}
    (first : Occurs raw index left) (second : Occurs raw index right) : left = right := by
  obtain ⟨view, tx, wire, member, spanEq⟩ := first
  have parsed := (decodeExact_view_iff _ _).2 wire
  obtain ⟨other, sameIndex, otherSpan⟩ := (occurs_iff_getElem? parsed).1 second
  have same : tx = other := Option.some.inj (member.symm.trans sameIndex)
  exact spanEq.symm.trans (same ▸ otherSpan)

theorem decodeExact_rejects_trailing (parsed : decodePrefix cursor = .ok (view, next))
    (trailing : next.position < cursor.limit) : decodeExact cursor = .error (.malformed .trailingBytes) :=
  Framing.decodeExact_rejects_trailing _ parsed trailing

/-- The mixed grammar conservatively includes every all-V1 frame. No offsets
are moved and the original header/count/transaction representations are retained. -/
theorem ViewWireSpec.fromV1 {v1 : V1.View} (wire : V1.ViewWireSpec cursor v1 next) :
    ViewWireSpec cursor (View.fromV1 v1) next :=
  Framing.WireSpec.map_elements wire Transaction.Legacy.View.v1 (fun h => h)

/-- Embedding a framed V1 payload preserves its actual consumed endpoint. -/
theorem decodePrefix_includesV1 {v1 : V1.View} (parsed : V1.decodePrefix cursor = .ok (v1, next)) :
    decodePrefix cursor = .ok (View.fromV1 v1, next) :=
  (decodePrefix_view_iff _ _ _).2 (ViewWireSpec.fromV1 ((V1.decodePrefix_view_iff _ _ _).1 parsed))

theorem decodeExact_includesV1 {v1 : V1.View} (parsed : V1.decodeExact cursor = .ok v1) :
    decodeExact cursor = .ok (View.fromV1 v1) :=
  (decodeExact_view_iff _ _).2 (ViewWireSpec.fromV1 ((V1.decodeExact_view_iff _ _).1 parsed))

/-- Materialization changes only the sum injection, not the V1 values or opaque scripts. -/
theorem materialize_fromV1 (view : V1.View) :
    View.materialize (View.fromV1 view) = Value.fromV1 (V1.View.materialize view) := by
  simp [View.materialize, View.fromV1, Value.fromV1, V1.View.materialize,
    Framing.View.materialize, Framing.View.mapElements, Framing.Value.mapElements,
    List.map_map, Function.comp_def, Transaction.Legacy.View.materialize]

end Zcash.Block.Legacy
