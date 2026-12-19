module

public import Zcash.Experimental.NU8.Block.WireExec
public import Zcash.Block.Framing.Proofs
import Zcash.Transaction.Supported.LocalityProofs
import Zcash.Transaction.V7.Envelope.Proofs

@[expose] public section

namespace Zcash.Experimental.NU8.Block.Wire

open Zcash.Encoding.Fields
open Zcash.Transaction

theorem txMinimum : ElementMinimum minimumTransactionBytes TxSpec := by
  intro c tx n source
  cases tx with
  | old v => exact Supported.elementMinimum source
  | v7 v =>
    have a := source.advances
    obtain ⟨h, d, e, header, ds, _, es, _, auth⟩ := source.2.2.1
    have first := header.consumes.position_eq
    have b := ds.advances V7.Envelope.deltaMinimum
    have f := es.advances V7.Envelope.bundleMinimum
    have g := auth.advances V7.Envelope.bundleMinimum
    have bp := b.position_le
    have fp := f.position_le
    have gp := g.position_le
    exact ⟨a.1, a.2.1, a.2.2.1, by dsimp [minimumTransactionBytes]; omega, a.2.2.2.2⟩

private theorem txSpan : Zcash.Block.Framing.ElementSpan TxSpec Tx.span := by
  intro c tx n source
  cases tx with
  | old v => exact ⟨source.start_eq, source.stop_eq⟩
  | v7 v => exact ⟨by simpa [Tx.span, V7.Envelope.View.span] using congrArg Cursor.position source.1,
      by simpa [Tx.span, V7.Envelope.View.span] using source.2.1⟩

private theorem txCursor {c n : Cursor} {tx : Tx} (source : TxSpec c tx n) : tx.cursor = c := by
  cases tx with
  | old v => exact source.cursor_eq
  | v7 v => exact source.1

private theorem txNext {c n : Cursor} {tx : Tx} (source : TxSpec c tx n) : tx.next = n := by
  cases tx with
  | old v => exact source.next_eq
  | v7 v => exact source.next_eq

private theorem decodeTxPrefix_sound {c n : Cursor} {tx : Tx}
    (parsed : decodeTxPrefix c = .ok (tx, n)) : TxSpec c tx n := by
  cases old : Supported.decodePrefix c with
  | ok pair =>
      obtain ⟨v, last⟩ := pair
      have eq : Tx.old v = tx ∧ last = n := by
        simpa [decodeTxPrefix, old] using parsed
      obtain ⟨rfl, rfl⟩ := eq
      exact (Supported.decodePrefix_view_iff _ _ _).1 old
  | error err =>
      cases err with
      | unsupported envelope =>
          by_cases selected : envelope.version.original = 0x80000007 ∧
              envelope.groupId = some 0x8787a320
          · cases fresh : V7.Envelope.decodePrefix c with
            | error e => simp [decodeTxPrefix, old, selected, fresh, Except.map, Except.mapError] at parsed
            | ok pair =>
                obtain ⟨v, last⟩ := pair
                have eq : Tx.v7 v = tx ∧ last = n := by
                  simpa [decodeTxPrefix, old, selected, fresh, Except.map, Except.mapError] using parsed
                obtain ⟨rfl, rfl⟩ := eq
                exact (V7.Envelope.decodePrefix_iff _ _ _).1 fresh
          · simp [decodeTxPrefix, old, selected] at parsed
      | envelope e => simp [decodeTxPrefix, old] at parsed
      | v1 e => simp [decodeTxPrefix, old] at parsed
      | effectiveV2 e => simp [decodeTxPrefix, old] at parsed
      | v3 e => simp [decodeTxPrefix, old] at parsed
      | v4 e => simp [decodeTxPrefix, old] at parsed
      | v5 e => simp [decodeTxPrefix, old] at parsed
      | v6 e => simp [decodeTxPrefix, old] at parsed
      | trailingBytes => simp [decodeTxPrefix, old] at parsed

private theorem v7_old_unsupported {c n : Cursor} {v : V7.Envelope.View}
    (source : V7.Envelope.ViewWireSpec c v n) :
    Supported.decodePrefix c = .error (.unsupported
      ⟨⟨0x80000007⟩, some 0x8787a320⟩) := by
  obtain ⟨h, d, e, header, ds, de, es, ee, auth⟩ := source.2.2.1
  obtain ⟨a, b, q, word, group, selected, branch, expiry⟩ := header
  have word' : VersionWord.WireSpec c ⟨0x80000007⟩ a := by
    refine ⟨?_, ?_⟩
    · simpa [selected.1] using word
    · exact ⟨rfl, rfl⟩
  let env : Envelope.View := ⟨⟨c.position, b.position⟩, ⟨⟨0x80000007⟩, some 0x8787a320⟩⟩
  have envWire : Envelope.ViewWireSpec c env b := by
    refine ⟨rfl, rfl, a, word', ?_⟩
    change Zcash.Encoding.Words.UInt32WireSpec a 0x8787a320 b
    exact ⟨v.header.group, group, by simp [selected.2]⟩
  have read := (Envelope.read_iff c env b).2 envWire
  apply (Supported.decodePrefix_unsupported_iff _ _).2
  refine ⟨env, b, read, rfl, ?_⟩
  decide

theorem decodeTxPrefix_iff (c : Cursor) (tx : Tx) (n : Cursor) :
    decodeTxPrefix c = .ok (tx, n) ↔ TxSpec c tx n := by
  constructor
  · exact decodeTxPrefix_sound
  · intro source
    cases tx with
    | old v =>
        have parsed := (Supported.decodePrefix_view_iff c v n).2 source
        simp [decodeTxPrefix, parsed]
    | v7 v =>
        have old := v7_old_unsupported source
        have parsed := (V7.Envelope.decodePrefix_iff c v n).2 source
        simp [decodeTxPrefix, old, parsed, Except.map, Except.mapError]

theorem decodePrefixWithBudget_iff (budget : Nat) (cursor : Cursor) (view : View) (next : Cursor) :
    decodePrefixWithBudget budget cursor = .ok (view, next) ↔
      ViewWireSpec cursor view next ∧ view.transactions.length ≤ budget :=
  Zcash.Block.Framing.decodePrefixWithBudget_iff budget decodeTxPrefix decodeTxPrefix_iff
    (by decide) txMinimum

theorem decodePrefix_view_iff (cursor : Cursor) (view : View) (next : Cursor) :
    decodePrefix cursor = .ok (view, next) ↔ ViewWireSpec cursor view next :=
  Zcash.Block.Framing.decodePrefix_view_iff decodeTxPrefix decodeTxPrefix_iff (by decide) txMinimum

theorem decodeExactWithBudget_iff (budget : Nat) (cursor : Cursor) (view : View) :
    decodeExactWithBudget budget cursor = .ok view ↔
      ViewWireSpec cursor view { cursor with position := cursor.limit } ∧
        view.transactions.length ≤ budget :=
  Zcash.Block.Framing.decodeExactWithBudget_view_iff budget decodeTxPrefix decodeTxPrefix_iff
    (by decide) txMinimum

theorem decodeExact_view_iff (cursor : Cursor) (view : View) :
    decodeExact cursor = .ok view ↔
      ViewWireSpec cursor view { cursor with position := cursor.limit } :=
  Zcash.Block.Framing.decodeExact_view_iff decodeTxPrefix decodeTxPrefix_iff (by decide) txMinimum

theorem decodePrefixWithBudget_sound {budget : Nat} {cursor next : Cursor} {view : View}
    (parsed : decodePrefixWithBudget budget cursor = .ok (view, next)) :
    ViewWireSpec cursor view next ∧ view.transactions.length ≤ budget :=
  (decodePrefixWithBudget_iff _ _ _ _).1 parsed

theorem decodePrefix_sound {cursor next : Cursor} {view : View}
    (parsed : decodePrefix cursor = .ok (view, next)) : ViewWireSpec cursor view next :=
  (decodePrefix_view_iff _ _ _).1 parsed

theorem decodeExactWithBudget_sound {budget : Nat} {cursor : Cursor} {view : View}
    (parsed : decodeExactWithBudget budget cursor = .ok view) :
    ViewWireSpec cursor view { cursor with position := cursor.limit } ∧
      view.transactions.length ≤ budget :=
  (decodeExactWithBudget_iff _ _ _).1 parsed

theorem decodeExact_sound {cursor : Cursor} {view : View}
    (parsed : decodeExact cursor = .ok view) :
    ViewWireSpec cursor view { cursor with position := cursor.limit } :=
  (decodeExact_view_iff _ _).1 parsed

variable {cursor next : Cursor} {view : View}

theorem TxSpec.span_start {c n : Cursor} {tx : Tx} (source : TxSpec c tx n) :
    tx.span.start = tx.cursor.position := by
  rw [(txSpan source).1, txCursor source]

theorem TxSpec.old_restrict_exact {c n : Cursor} {v : Supported.View}
    (source : TxSpec c (.old v) n) :
    let exactCursor := (Tx.old v).source
    Supported.ViewWireSpec exactCursor (v.withCursor exactCursor)
      { exactCursor with position := exactCursor.limit } := by
  have restricted := (show Supported.ViewWireSpec c v n from source).restrict_exact
  have cEq := source.cursor_eq
  have startEq := source.start_eq
  have stopEq := source.stop_eq
  simpa [Tx.source, Tx.cursor, Tx.span, startEq, stopEq, cEq] using restricted

theorem ViewWireSpec.advances (wire : ViewWireSpec cursor view next) :
    cursor.AdvancesAtLeast next 141 :=
  Zcash.Block.Framing.WireSpec.advances wire txMinimum

theorem ViewWireSpec.next_eq (wire : ViewWireSpec cursor view next) : view.next = next :=
  Zcash.Block.Framing.WireSpec.next_eq wire txMinimum

theorem viewWireSpec_unique {other : View} {otherNext : Cursor}
    (first : ViewWireSpec cursor view next) (second : ViewWireSpec cursor other otherNext) :
    view = other ∧ next = otherNext := by
  have a := (decodePrefix_view_iff _ _ _).2 first
  have b := (decodePrefix_view_iff _ _ _).2 second
  exact Prod.mk.inj (Except.ok.inj (a.symm.trans b))

theorem decodeExact_rejects_trailing (parsed : decodePrefix cursor = .ok (view, next))
    (trailing : next.position < cursor.limit) :
    decodeExact cursor = .error (.malformed .trailingBytes) :=
  Zcash.Block.Framing.decodeExact_rejects_trailing _ parsed trailing

theorem ViewWireSpec.count (wire : ViewWireSpec cursor view next) :
    CompactSize64Spec { cursor with position := view.countSpan.start }
      view.transactions.length { cursor with position := view.countSpan.stop } :=
  Zcash.Block.Framing.WireSpec.count wire

theorem ViewWireSpec.coverage (wire : ViewWireSpec cursor view next) :
    Zcash.Block.Framing.Covers view.span.start
      (view.header.span :: view.countSpan :: view.transactions.map Tx.span) view.span.stop :=
  Zcash.Block.Framing.WireSpec.coverage wire Tx.span txSpan (by decide) txMinimum

theorem ViewWireSpec.transaction_at (wire : ViewWireSpec cursor view next)
    {index : Nat} {tx : Tx} (member : view.transactions[index]? = some tx) :
    TxSpec tx.cursor tx tx.next ∧ tx.cursor.bytes = cursor.bytes ∧
      tx.cursor.limit = cursor.limit ∧ tx.span.Within view.span ∧
      tx.source = ⟨cursor.bytes, tx.span.start, tx.span.stop⟩ := by
  obtain ⟨first, last, source, bytes, limit, within⟩ :=
    Zcash.Block.Framing.WireSpec.transaction_at wire txMinimum Tx.span txSpan member
  have c := txCursor source
  have n := txNext source
  refine ⟨by simpa only [c, n] using source, by simpa only [c] using bytes,
    by simpa only [c] using limit, within, ?_⟩
  simp only [Tx.source, c, bytes]

theorem ViewWireSpec.transactions_ordered (wire : ViewWireSpec cursor view next)
    {i j : Nat} {left right : Tx} (order : i < j)
    (earlier : view.transactions[i]? = some left) (later : view.transactions[j]? = some right) :
    left.span.stop ≤ right.span.start :=
  Zcash.Block.Framing.WireSpec.transactions_ordered wire Tx.span txSpan (by decide) txMinimum
    order earlier later

end Zcash.Experimental.NU8.Block.Wire
