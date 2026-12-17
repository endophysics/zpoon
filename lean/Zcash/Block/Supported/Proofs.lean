module

public import Zcash.Block.Framing.Proofs
public import Zcash.Block.Legacy.Proofs
public import Zcash.Block.Supported.Exec
public import Zcash.Transaction.Supported.Proofs
public import Zcash.Transaction.V5.Proofs

@[expose] public section

namespace Zcash.Block.Supported

open Zcash.Encoding.Fields
abbrev Tx := Transaction.Supported.View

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

/-- An indexed V5 element retains its own transaction grammar at the exact
framed block occurrence, including the original backing array and limit. -/
theorem ViewWireSpec.v5_transaction_at (wire : ViewWireSpec cursor view next)
    {index : Nat} {body : Transaction.V5.View}
    (member : view.transactions[index]? = some (.v5 body)) :
    Transaction.V5.ViewWireSpec body.cursor body body.next ∧
      body.cursor.bytes = cursor.bytes ∧ body.cursor.limit = cursor.limit ∧
        body.span.Within view.span := by
  obtain ⟨source, bytes, limit, within⟩ := wire.transaction_at member
  exact ⟨source, bytes, limit, within⟩

/-- An indexed V6 element retains its own transaction grammar at the exact
framed block occurrence, including the original backing array and limit. -/
theorem ViewWireSpec.v6_transaction_at (wire : ViewWireSpec cursor view next)
    {index : Nat} {body : Transaction.V6.View}
    (member : view.transactions[index]? = some (.v6 body)) :
    Transaction.V6.ViewWireSpec body.cursor body body.next ∧
      body.cursor.bytes = cursor.bytes ∧ body.cursor.limit = cursor.limit ∧
        body.span.Within view.span := by
  obtain ⟨source, bytes, limit, within⟩ := wire.transaction_at member
  exact ⟨source, bytes, limit, within⟩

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

/-- A parsed V5 transaction at an exact block index has exactly its retained
source extent as the block occurrence. -/
theorem occurs_v5_iff_span {raw : ByteArray} {index : Nat} {span : Span}
    {body : Transaction.V5.View}
    (parsed : decodeExact ⟨raw, 0, raw.size⟩ = .ok view)
    (member : view.transactions[index]? = some (.v5 body)) :
    Occurs raw index span ↔ span = body.span := by
  constructor
  · intro occurs
    obtain ⟨tx, sameIndex, sameSpan⟩ := (occurs_iff_getElem? parsed).1 occurs
    have same : tx = .v5 body := Option.some.inj (sameIndex.symm.trans member)
    subst tx
    exact sameSpan.symm
  · intro same
    subst span
    exact (occurs_iff_getElem? parsed).2 ⟨.v5 body, member, rfl⟩

theorem occurs_v5_of_getElem? {raw : ByteArray} {index : Nat}
    {body : Transaction.V5.View}
    (parsed : decodeExact ⟨raw, 0, raw.size⟩ = .ok view)
    (member : view.transactions[index]? = some (.v5 body)) :
    Occurs raw index body.span :=
  (occurs_v5_iff_span parsed member).2 rfl

/-- A parsed V6 transaction at an exact block index has exactly its retained
source extent as the block occurrence. -/
theorem occurs_v6_iff_span {raw : ByteArray} {index : Nat} {span : Span}
    {body : Transaction.V6.View}
    (parsed : decodeExact ⟨raw, 0, raw.size⟩ = .ok view)
    (member : view.transactions[index]? = some (.v6 body)) :
    Occurs raw index span ↔ span = body.span := by
  constructor
  · intro occurs
    obtain ⟨tx, sameIndex, sameSpan⟩ := (occurs_iff_getElem? parsed).1 occurs
    have same : tx = .v6 body := Option.some.inj (sameIndex.symm.trans member)
    subst tx
    exact sameSpan.symm
  · intro same
    subst span
    exact (occurs_iff_getElem? parsed).2 ⟨.v6 body, member, rfl⟩

theorem occurs_v6_of_getElem? {raw : ByteArray} {index : Nat}
    {body : Transaction.V6.View}
    (parsed : decodeExact ⟨raw, 0, raw.size⟩ = .ok view)
    (member : view.transactions[index]? = some (.v6 body)) :
    Occurs raw index body.span :=
  (occurs_v6_iff_span parsed member).2 rfl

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

theorem OldComponentWireSpec.toSupported {first last : Cursor}
    {transaction : Transaction.Supported.View}
    (source : OldComponentWireSpec first transaction last) :
    Transaction.Supported.ViewWireSpec first transaction last := by
  cases transaction with
  | legacy body => exact source
  | v3 body => exact source
  | v4 body => exact False.elim source
  | v5 body => exact False.elim source
  | v6 body => exact False.elim source

theorem OldComponentWireSpec.component {first last : Cursor}
    {transaction : Transaction.Supported.View}
    (source : OldComponentWireSpec first transaction last) :
    OldComponent transaction := by
  cases transaction <;> simp [OldComponentWireSpec, OldComponent] at source ⊢

private theorem oldSteps_toSupported {count : Nat} {first last : Cursor}
    {transactions : List Transaction.Supported.View}
    (steps : Steps OldComponentWireSpec count first transactions last) :
    Steps Transaction.Supported.ViewWireSpec count first transactions last := by
  induction steps with
  | nil => exact .nil _
  | cons source _ tail => exact .cons source.toSupported tail

private theorem oldSteps_components {count : Nat} {first last : Cursor}
    {transactions : List Transaction.Supported.View}
    (steps : Steps OldComponentWireSpec count first transactions last) :
    ∀ transaction ∈ transactions, OldComponent transaction := by
  induction steps with
  | nil => simp
  | cons source _ tail =>
    intro transaction member
    rcases List.mem_cons.mp member with rfl | rest
    · exact source.component
    · exact tail transaction rest

/-- A mixed Legacy/V3 Framing derivation is itself a current block derivation
with exactly the same header, count, indexed transaction coordinates, endpoint,
and view fields; each retained transaction exposes its old-component witness. -/
theorem ViewWireSpec.fromOldComponents {old : View}
    (wire : OldViewWireSpec cursor old next) :
    ViewWireSpec cursor old next ∧
      ∀ transaction ∈ old.transactions, OldComponent transaction := by
  rcases wire with ⟨cursorEq, startEq, stopEq, afterHeader, header,
    ⟨count, afterCount, countWire, length, steps⟩, countSpan⟩
  exact ⟨⟨cursorEq, startEq, stopEq, afterHeader, header,
    ⟨count, afterCount, countWire, length, oldSteps_toSupported steps⟩, countSpan⟩,
    oldSteps_components steps⟩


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

/-- Each historical transaction grammar contributes its exact framing steps to
the current block relation without a separately archived block union. -/
theorem ViewWireSpec.fromV1 {v1 : V1.View} (wire : V1.ViewWireSpec cursor v1 next) :
    ViewWireSpec cursor (View.fromV1 v1) next :=
  Framing.WireSpec.map_elements wire Transaction.Supported.View.fromV1
    (fun source => Transaction.Supported.ViewWireSpec.fromV1 source)

theorem decodePrefix_includesV1 {v1 : V1.View}
    (parsed : V1.decodePrefix cursor = .ok (v1, next)) :
    decodePrefix cursor = .ok (View.fromV1 v1, next) :=
  (decodePrefix_view_iff _ _ _).2
    (ViewWireSpec.fromV1 ((V1.decodePrefix_view_iff _ _ _).1 parsed))

theorem decodeExact_includesV1 {v1 : V1.View} (parsed : V1.decodeExact cursor = .ok v1) :
    decodeExact cursor = .ok (View.fromV1 v1) :=
  (decodeExact_view_iff _ _).2
    (ViewWireSpec.fromV1 ((V1.decodeExact_view_iff _ _).1 parsed))

theorem ViewWireSpec.fromEffectiveV2
    {effectiveV2 : Framing.View Zcash.Transaction.EffectiveV2.View}
    (wire : Framing.WireSpec Zcash.Transaction.EffectiveV2.ViewWireSpec cursor effectiveV2 next) :
    ViewWireSpec cursor (View.fromEffectiveV2 effectiveV2) next :=
  Framing.WireSpec.map_elements wire Transaction.Supported.View.fromEffectiveV2
    (fun source => Transaction.Supported.ViewWireSpec.fromEffectiveV2 source)

theorem ViewWireSpec.fromV3 {v3 : Framing.View Zcash.Transaction.V3.View}
    (wire : Framing.WireSpec Zcash.Transaction.V3.ViewWireSpec cursor v3 next) :
    ViewWireSpec cursor (View.fromV3 v3) next :=
  Framing.WireSpec.map_elements wire Transaction.Supported.View.fromV3
    (fun source => Transaction.Supported.ViewWireSpec.fromV3 source)

theorem ViewWireSpec.fromV4 {v4 : Framing.View Zcash.Transaction.V4.View}
    (wire : Framing.WireSpec Zcash.Transaction.V4.ViewWireSpec cursor v4 next) :
    ViewWireSpec cursor (View.fromV4 v4) next :=
  Framing.WireSpec.map_elements wire Transaction.Supported.View.fromV4
    (fun source => Transaction.Supported.ViewWireSpec.fromV4 source)

theorem ViewWireSpec.fromV5 {v5 : Framing.View Zcash.Transaction.V5.View}
    (wire : Framing.WireSpec Zcash.Transaction.V5.ViewWireSpec cursor v5 next) :
    ViewWireSpec cursor (View.fromV5 v5) next :=
  Framing.WireSpec.map_elements wire Transaction.Supported.View.fromV5
    (fun source => Transaction.Supported.ViewWireSpec.fromV5 source)

theorem ViewWireSpec.fromV6 {v6 : Framing.View Zcash.Transaction.V6.View}
    (wire : Framing.WireSpec Zcash.Transaction.V6.ViewWireSpec cursor v6 next) :
    ViewWireSpec cursor (View.fromV6 v6) next :=
  Framing.WireSpec.map_elements wire Transaction.Supported.View.fromV6
    (fun source => Transaction.Supported.ViewWireSpec.fromV6 source)



/-- Materialization changes only the branch injection, retaining headers,
counts, transaction order, and each transaction's opaque source fields. -/
theorem materialize_fromV1 (view : V1.View) :
    View.materialize (View.fromV1 view) = Value.fromV1 (V1.View.materialize view) := by
  simp [Zcash.Block.V1.View.materialize, View.materialize, View.fromV1, Value.fromV1,
    Framing.View.materialize, Framing.View.mapElements, Framing.Value.mapElements, List.map_map,
    Function.comp_def, Transaction.Supported.View.materialize_fromV1]

theorem materialize_fromEffectiveV2
    (view : Framing.View Zcash.Transaction.EffectiveV2.View) :
    View.materialize (View.fromEffectiveV2 view) =
      Value.fromEffectiveV2
        (Framing.View.materialize Zcash.Transaction.EffectiveV2.View.materialize view) := by
  simp [View.materialize, View.fromEffectiveV2, Value.fromEffectiveV2, Framing.View.materialize,
    Framing.View.mapElements, Framing.Value.mapElements, List.map_map, Function.comp_def,
    Transaction.Supported.View.materialize_fromEffectiveV2]

theorem materialize_fromV3 (view : Framing.View Zcash.Transaction.V3.View) :
    View.materialize (View.fromV3 view) =
      Value.fromV3 (Framing.View.materialize Zcash.Transaction.V3.View.materialize view) := by
  simp [View.materialize, View.fromV3, Value.fromV3, Framing.View.materialize,
    Framing.View.mapElements, Framing.Value.mapElements, List.map_map, Function.comp_def,
    Transaction.Supported.View.materialize_fromV3]

theorem materialize_fromV4 (view : Framing.View Zcash.Transaction.V4.View) :
    View.materialize (View.fromV4 view) =
      Value.fromV4 (Framing.View.materialize Zcash.Transaction.V4.View.materialize view) := by
  simp [View.materialize, View.fromV4, Value.fromV4, Framing.View.materialize,
    Framing.View.mapElements, Framing.Value.mapElements, List.map_map, Function.comp_def,
    Transaction.Supported.View.materialize_fromV4]

theorem materialize_fromV5 (view : Framing.View Zcash.Transaction.V5.View) :
    View.materialize (View.fromV5 view) =
      Value.fromV5 (Framing.View.materialize Zcash.Transaction.V5.View.materialize view) := by
  simp [View.materialize, View.fromV5, Value.fromV5, Framing.View.materialize,
    Framing.View.mapElements, Framing.Value.mapElements, List.map_map, Function.comp_def,
    Transaction.Supported.View.materialize_fromV5]

theorem materialize_fromV6 (view : Framing.View Zcash.Transaction.V6.View) :
    View.materialize (View.fromV6 view) =
      Value.fromV6 (Framing.View.materialize Zcash.Transaction.V6.View.materialize view) := by
  simp [View.materialize, View.fromV6, Value.fromV6, Framing.View.materialize,
    Framing.View.mapElements, Framing.Value.mapElements, List.map_map, Function.comp_def,
    Transaction.Supported.View.materialize_fromV6]


end Zcash.Block.Supported
