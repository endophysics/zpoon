import Zcash.Block.V1.Exec
import Zcash.Block.Framing.Proofs
import Zcash.Transaction.V1.LocalityProofs

namespace Zcash.Block.V1

open Zcash.Encoding.Fields
private abbrev Tx := Transaction.V1.View

private theorem counted_advance {α : Type} {elementSpec : Cursor → α → Cursor → Prop}
    {minimum : Nat} {cursor next : Cursor} {values : List α}
    (wire : CountedSpec elementSpec cursor values next)
    (minBound : ElementMinimum minimum elementSpec) : cursor.position + 1 ≤ next.position := by
  obtain ⟨count, _, countWire, _, steps⟩ := wire
  have countEnd := countWire.consumes.position_eq
  have tail := (steps_preserve_view minBound steps).2.2
  have width := compactSizeWidth_positive count
  omega

/-- The minimum V1 serialization is the four-byte version word, two canonical
counts (at least one byte each), and the four-byte lock time. -/
theorem transactionWireMinimum : ElementMinimum 10 Transaction.V1.ViewWireSpec := by
  intro cursor tx next source
  obtain ⟨_, _, _, version, _, inputs, outputs, locktime⟩ := source.2.2.2
  obtain ⟨_, lockWord, _⟩ := locktime
  have ver := version.1.1
  have ins := inputs.advances Transaction.V1.inputWireMinimum
  have outs := outputs.advances Transaction.V1.outputWireMinimum
  have lock := lockWord.1
  have inputsWidth := counted_advance inputs Transaction.V1.inputWireMinimum
  have outputsWidth := counted_advance outputs Transaction.V1.outputWireMinimum
  have verPos := ver.position_eq
  have lockPos := lock.position_eq
  have limitChain := outs.2.2.1.trans (ins.2.2.1.trans ver.limit_eq)
  exact ⟨ver.1, lock.bytes_eq.trans (outs.2.1.trans (ins.2.1.trans ver.bytes_eq)),
    lock.limit_eq.trans limitChain, by omega, limitChain ▸ lock.2.2⟩

private theorem positive : 0 < minimumTransactionBytes := by decide

private theorem transactionSpan : Framing.ElementSpan Transaction.V1.ViewWireSpec
    Transaction.V1.View.span := fun h => ⟨h.2.1, h.2.2.1⟩

variable {cursor next : Cursor} {view : View}

/-- Explicit budget adequacy is a count premise, separate from the grammar. -/
theorem decodePrefixWithBudget_iff (budget : Nat) (cursor : Cursor) (view : View) (next : Cursor) :
    decodePrefixWithBudget budget cursor = .ok (view, next) ↔
      ViewWireSpec cursor view next ∧ view.transactions.length ≤ budget :=
  Framing.decodePrefixWithBudget_iff budget _ Transaction.V1.decodePrefix_view_iff positive transactionWireMinimum

theorem decodeExactWithBudget_iff (budget : Nat) (cursor : Cursor) (view : View) :
    decodeExactWithBudget budget cursor = .ok view ↔
      ViewWireSpec cursor view { cursor with position := cursor.limit } ∧
        view.transactions.length ≤ budget :=
  Framing.decodeExactWithBudget_view_iff budget _ Transaction.V1.decodePrefix_view_iff positive transactionWireMinimum

/-- The default budget is derived from the positive V1 wire minimum. -/
theorem decodePrefix_view_iff (cursor : Cursor) (view : View) (next : Cursor) :
    decodePrefix cursor = .ok (view, next) ↔ ViewWireSpec cursor view next :=
  Framing.decodePrefix_view_iff _ Transaction.V1.decodePrefix_view_iff positive transactionWireMinimum

theorem decodeExact_view_iff (cursor : Cursor) (view : View) :
    decodeExact cursor = .ok view ↔ ViewWireSpec cursor view { cursor with position := cursor.limit } :=
  Framing.decodeExact_view_iff _ Transaction.V1.decodePrefix_view_iff positive transactionWireMinimum

theorem ViewWireSpec.advances (wire : ViewWireSpec cursor view next) : cursor.AdvancesAtLeast next 141 :=
  Framing.WireSpec.advances wire transactionWireMinimum

theorem ViewWireSpec.next_eq (wire : ViewWireSpec cursor view next) : view.next = next :=
  Framing.WireSpec.next_eq wire transactionWireMinimum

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
      (view.header.span :: view.countSpan :: view.transactions.map Transaction.V1.View.span)
      view.span.stop :=
  Framing.WireSpec.coverage wire Transaction.V1.View.span transactionSpan positive transactionWireMinimum

/-- Looking up an index supplies its independently framed V1 view with the
original backing array and cursor limit. No native extent is used. -/
theorem ViewWireSpec.transaction_at (wire : ViewWireSpec cursor view next)
    {index : Nat} {tx : Tx} (member : view.transactions[index]? = some tx) :
    Transaction.V1.ViewWireSpec tx.cursor tx tx.next ∧
      tx.cursor.bytes = cursor.bytes ∧ tx.cursor.limit = cursor.limit ∧ tx.span.Within view.span := by
  obtain ⟨first, last, txWire, bytes, limit, within⟩ :=
    Framing.WireSpec.transaction_at wire transactionWireMinimum Transaction.V1.View.span transactionSpan member
  have c : tx.cursor = first := txWire.1
  have n := txWire.next_eq
  exact ⟨by simpa only [c, n] using txWire, by simpa only [c] using bytes,
    by simpa only [c] using limit, within⟩

/-- Distinct ordered indices are disjoint even for equal serialized values. -/
theorem ViewWireSpec.transactions_ordered (wire : ViewWireSpec cursor view next)
    {i j : Nat} {left right : Tx} (order : i < j)
    (earlier : view.transactions[i]? = some left) (later : view.transactions[j]? = some right) :
    left.span.stop ≤ right.span.start := by
  have cover := wire.coverage
  apply cover.separated (i := i + 2) (j := j + 2) (by omega)
  · change (view.transactions.map Transaction.V1.View.span)[i]? = some left.span
    simp [List.getElem?_map, earlier]
  · change (view.transactions.map Transaction.V1.View.span)[j]? = some right.span
    simp [List.getElem?_map, later]

/-- Relate exact decoded lookup to the independent occurrence relation for an
entire supplied payload. The matching source view and span are unique. -/
theorem occurs_iff_getElem? {raw : ByteArray} {index : Nat} {span : Span}
    (parsed : decodeExact ⟨raw, 0, raw.size⟩ = .ok view) :
    Occurs raw index span ↔ ∃ tx, view.transactions[index]? = some tx ∧ tx.span = span := by
  have source := (decodeExact_view_iff _ _).mp parsed
  constructor
  · rintro ⟨other, tx, otherWire, member, eq⟩
    have same := (viewWireSpec_unique source otherWire).1
    cases same
    exact ⟨tx, member, eq⟩
  · rintro ⟨tx, member, eq⟩
    exact ⟨view, tx, source, member, eq⟩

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

end Zcash.Block.V1
