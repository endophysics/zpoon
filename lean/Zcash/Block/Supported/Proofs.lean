import Zcash.Block.Framing.Proofs
import Zcash.Block.Legacy.Proofs
import Zcash.Block.Supported.Exec
import Zcash.Transaction.Supported.Proofs

namespace Zcash.Block.Supported

open Zcash.Encoding.Fields
private abbrev Tx := Transaction.Supported.View

private theorem positive : 0 < minimumTransactionBytes := by decide

private theorem transactionSpan : Framing.ElementSpan Transaction.Supported.ViewWireSpec
    Transaction.Supported.View.span := fun source => ⟨source.start_eq, source.stop_eq⟩

variable {cursor next : Cursor} {view : View}

/-- An explicit block budget bounds only the number of framed transactions. -/
theorem decodePrefixWithBudget_iff (budget : Nat) (cursor : Cursor) (view : View) (next : Cursor) :
    decodePrefixWithBudget budget cursor = .ok (view, next) ↔
      ViewWireSpec cursor view next ∧ view.transactions.length ≤ budget :=
  Framing.decodePrefixWithBudget_iff budget _ Transaction.Supported.decodePrefix_view_iff positive
    Transaction.Supported.elementMinimum

theorem decodeExactWithBudget_iff (budget : Nat) (cursor : Cursor) (view : View) :
    decodeExactWithBudget budget cursor = .ok view ↔
      ViewWireSpec cursor view { cursor with position := cursor.limit } ∧
        view.transactions.length ≤ budget :=
  Framing.decodeExactWithBudget_view_iff budget _ Transaction.Supported.decodePrefix_view_iff positive
    Transaction.Supported.elementMinimum

theorem decodePrefix_view_iff (cursor : Cursor) (view : View) (next : Cursor) :
    decodePrefix cursor = .ok (view, next) ↔ ViewWireSpec cursor view next :=
  Framing.decodePrefix_view_iff _ Transaction.Supported.decodePrefix_view_iff positive
    Transaction.Supported.elementMinimum

theorem decodeExact_view_iff (cursor : Cursor) (view : View) :
    decodeExact cursor = .ok view ↔
      ViewWireSpec cursor view { cursor with position := cursor.limit } :=
  Framing.decodeExact_view_iff _ Transaction.Supported.decodePrefix_view_iff positive
    Transaction.Supported.elementMinimum

theorem ViewWireSpec.advances (wire : ViewWireSpec cursor view next) : cursor.AdvancesAtLeast next 141 :=
  Framing.WireSpec.advances wire Transaction.Supported.elementMinimum

theorem ViewWireSpec.next_eq (wire : ViewWireSpec cursor view next) : view.next = next :=
  Framing.WireSpec.next_eq wire Transaction.Supported.elementMinimum

theorem viewWireSpec_unique {other : View} {otherNext : Cursor}
    (first : ViewWireSpec cursor view next) (second : ViewWireSpec cursor other otherNext) :
    view = other ∧ next = otherNext := by
  have h1 := (decodePrefix_view_iff _ _ _).2 first
  have h2 := (decodePrefix_view_iff _ _ _).2 second
  exact Prod.mk.inj (Except.ok.inj (h1.symm.trans h2))

theorem ViewWireSpec.count (wire : ViewWireSpec cursor view next) :
    CompactSize64Spec { cursor with position := view.countSpan.start }
      view.transactions.length { cursor with position := view.countSpan.stop } :=
  Framing.WireSpec.count wire

theorem ViewWireSpec.coverage (wire : ViewWireSpec cursor view next) :
    Framing.Covers view.span.start
      (view.header.span :: view.countSpan :: view.transactions.map Transaction.Supported.View.span)
      view.span.stop :=
  Framing.WireSpec.coverage wire Transaction.Supported.View.span transactionSpan positive
    Transaction.Supported.elementMinimum

/-- Indexed lookup supplies the complete original transaction frame and its
actual enclosing bytes and limit. -/
theorem ViewWireSpec.transaction_at (wire : ViewWireSpec cursor view next)
    {index : Nat} {tx : Tx} (member : view.transactions[index]? = some tx) :
    Transaction.Supported.ViewWireSpec tx.cursor tx tx.next ∧
      tx.cursor.bytes = cursor.bytes ∧ tx.cursor.limit = cursor.limit ∧ tx.span.Within view.span := by
  obtain ⟨first, last, txWire, bytes, limit, within⟩ :=
    Framing.WireSpec.transaction_at wire Transaction.Supported.elementMinimum
      Transaction.Supported.View.span transactionSpan member
  have c : tx.cursor = first := txWire.cursor_eq
  have n := txWire.next_eq
  exact ⟨by simpa only [c, n] using txWire, by simpa only [c] using bytes,
    by simpa only [c] using limit, within⟩

theorem ViewWireSpec.transactions_ordered (wire : ViewWireSpec cursor view next)
    {i j : Nat} {left right : Tx} (order : i < j)
    (earlier : view.transactions[i]? = some left) (later : view.transactions[j]? = some right) :
    left.span.stop ≤ right.span.start :=
  Framing.WireSpec.transactions_ordered wire _ transactionSpan positive
    Transaction.Supported.elementMinimum order earlier later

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
    (trailing : next.position < cursor.limit) :
    decodeExact cursor = .error (.malformed .trailingBytes) :=
  Framing.decodeExact_rejects_trailing _ parsed trailing

/-- Every framed old-union block embeds without changing any coordinates,
header/count data, or transaction representation. -/
theorem ViewWireSpec.fromLegacy {legacy : Legacy.View}
    (wire : Legacy.ViewWireSpec cursor legacy next) :
    ViewWireSpec cursor (View.fromLegacy legacy) next :=
  Framing.WireSpec.map_elements wire Transaction.Supported.View.legacy (fun source => source)

theorem decodePrefix_includesLegacy {legacy : Legacy.View}
    (parsed : Legacy.decodePrefix cursor = .ok (legacy, next)) :
    decodePrefix cursor = .ok (View.fromLegacy legacy, next) :=
  (decodePrefix_view_iff _ _ _).2
    (ViewWireSpec.fromLegacy ((Legacy.decodePrefix_view_iff _ _ _).1 parsed))

theorem decodeExact_includesLegacy {legacy : Legacy.View}
    (parsed : Legacy.decodeExact cursor = .ok legacy) :
    decodeExact cursor = .ok (View.fromLegacy legacy) :=
  (decodeExact_view_iff _ _).2
    (ViewWireSpec.fromLegacy ((Legacy.decodeExact_view_iff _ _).1 parsed))

/-- Materialization changes only the union injection on the old subset. -/
theorem materialize_fromLegacy (view : Legacy.View) :
    View.materialize (View.fromLegacy view) = Value.fromLegacy (Legacy.View.materialize view) := by
  simp [View.materialize, View.fromLegacy, Value.fromLegacy, Legacy.View.materialize,
    Framing.View.materialize, Framing.View.mapElements, Framing.Value.mapElements,
    List.map_map, Function.comp_def, Transaction.Supported.View.materialize]

/-- The all-V1 frame is retained through both union embeddings. -/
theorem ViewWireSpec.fromV1 {v1 : V1.View} (wire : V1.ViewWireSpec cursor v1 next) :
    ViewWireSpec cursor (View.fromV1 v1) next := by
  apply ViewWireSpec.fromLegacy
  exact Legacy.ViewWireSpec.fromV1 wire

theorem decodePrefix_includesV1 {v1 : V1.View}
    (parsed : V1.decodePrefix cursor = .ok (v1, next)) :
    decodePrefix cursor = .ok (View.fromV1 v1, next) :=
  (decodePrefix_view_iff _ _ _).2 (ViewWireSpec.fromV1 ((V1.decodePrefix_view_iff _ _ _).1 parsed))

theorem decodeExact_includesV1 {v1 : V1.View} (parsed : V1.decodeExact cursor = .ok v1) :
    decodeExact cursor = .ok (View.fromV1 v1) :=
  (decodeExact_view_iff _ _).2 (ViewWireSpec.fromV1 ((V1.decodeExact_view_iff _ _).1 parsed))

theorem materialize_fromV1 (view : V1.View) :
    View.materialize (View.fromV1 view) = Value.fromV1 (V1.View.materialize view) := by
  calc
    View.materialize (View.fromV1 view) =
        Value.fromLegacy (Legacy.View.materialize (Legacy.View.fromV1 view)) :=
      materialize_fromLegacy _
    _ = Value.fromLegacy (Legacy.Value.fromV1 (V1.View.materialize view)) :=
      congrArg Value.fromLegacy (Legacy.materialize_fromV1 view)


end Zcash.Block.Supported
