module

public import Zcash.Pools.Sprout.Wire.Proofs
public import Zcash.Transaction.Legacy.Proofs
public import Zcash.Validation.Historical.LegacyProjectionExec

@[expose] public section

namespace Zcash.Validation.Historical.LegacyProjection

open Zcash.Encoding.Fields (Cursor Span)
open Zcash.Transaction

attribute [local simp] bind pure Except.bind Except.pure Except.mapError

/-- Exact parsing derives the independent tagged legacy view and its
C++-compatible historical record in both directions, subject only to the
historical output-ordinal capacity. -/
theorem decodeExact_iff (digest : Digest) (cursor : Cursor) (tx : Transaction)
    (view : Zcash.Transaction.Legacy.View) :
    decodeExact digest cursor = .ok (tx, view) ↔ DerivedFrom digest cursor tx view := by
  unfold decodeExact DerivedFrom
  rw [← Zcash.Transaction.Legacy.decodeExact_view_iff]
  cases parsed : Zcash.Transaction.Legacy.decodeExact cursor with
  | error error => simp
  | ok actual =>
      by_cases bounded : actual.outputs.length ≤ UInt32.size
      · constructor
        · intro decoded
          have equal : fields digest cursor actual bounded = tx ∧ actual = view := by
            simpa [bounded] using decoded
          rcases equal with ⟨rfl, rfl⟩
          exact ⟨rfl, bounded, rfl⟩
        · rintro ⟨equal, _, rfl⟩
          cases equal
          simp [bounded]
      · constructor
        · simp [bounded]
        · rintro ⟨equal, found, _⟩
          cases equal
          exact (bounded found).elim

/-- Successful native checks are exactly full agreement with an independently
specified C++-compatible transaction. The result is derived only from bytes. -/
theorem check_iff (digest : Digest) (cursor : Cursor) (native tx : Transaction) :
    check digest cursor native = .ok tx ↔ SourceFields digest cursor tx ∧ native = tx := by
  constructor
  · intro accepted
    unfold check at accepted
    cases decoded : decodeExact digest cursor with
    | error error => simp [decoded] at accepted
    | ok pair =>
        rcases pair with ⟨actual, view⟩
        by_cases same : native = actual
        · have equal : actual = tx := by simpa [decoded, same] using accepted
          subst tx
          exact ⟨⟨view, (decodeExact_iff digest cursor actual view).1 decoded⟩, same⟩
        · simp [decoded, same] at accepted
  · rintro ⟨⟨view, source⟩, same⟩
    have decoded := (decodeExact_iff digest cursor tx view).2 source
    simp [check, decoded, same]

/-- The returned view, transaction-ID preimage, and recorded size name exactly
the bounded original transaction slice, including a possible JoinSplit tail. -/
theorem original_binding {digest : Digest} {cursor : Cursor} {tx : Transaction}
    {view : Zcash.Transaction.Legacy.View} (source : DerivedFrom digest cursor tx view) :
    view.span.extract view.cursor.bytes = originalBytes cursor ∧
      tx.hash = digest (originalBytes cursor) ∧ tx.rawSize = (originalBytes cursor).size := by
  rcases source with ⟨wire, bounded, rfl⟩
  have valid := wire.advances.1
  refine ⟨?_, rfl, ?_⟩
  · unfold Span.extract originalBytes
    rw [wire.cursor_eq, wire.start_eq, wire.stop_eq]
  · simp [fields, fieldsWithJoinSplits, originalBytes, Nat.min_eq_left valid.2]

/-- The V1 and effective-V2 layouts retain their historical empty Sapling
components in the native-compatible projection. -/
theorem fields_sapling_defaults (digest : Digest) (cursor : Cursor)
    (view : Zcash.Transaction.Legacy.View) (bounded : view.outputs.length ≤ UInt32.size) :
    (fields digest cursor view bounded).saplingBalance = 0 ∧
      (fields digest cursor view bounded).saplingSpends = [] ∧
      (fields digest cursor view bounded).saplingCommitments = [] := by
  cases view <;> exact ⟨rfl, rfl, rfl⟩

/-- The unsigned-source legacy projection keeps the same empty Sapling
components as the native-compatible one. -/
theorem sourceFields_sapling_defaults (digest : Digest) (cursor : Cursor)
    (view : Zcash.Transaction.Legacy.View) (bounded : view.outputs.length ≤ UInt32.size) :
    (sourceFields digest cursor view bounded).saplingBalance = 0 ∧
      (sourceFields digest cursor view bounded).saplingSpends = [] ∧
      (sourceFields digest cursor view bounded).saplingCommitments = [] := by
  cases view <;> exact ⟨rfl, rfl, rfl⟩

/-- Each retained raw public value is equal to the C++ signed amount only below
the sign bit. The premise is the unsigned source-money predicate, not a parser
restriction or a claim about malformed records. -/
theorem sourceJoinSplits_eq_nativeJoinSplits (maxMoney : Nat)
    (maximumBelowSign : maxMoney < 9_223_372_036_854_775_808)
    (view : Zcash.Transaction.Legacy.View) (within : AmountsWithin maxMoney view) :
    sourceJoinSplits view = nativeJoinSplits view := by
  cases view with
  | v1 body => rfl
  | effectiveV2 body =>
      apply List.map_congr_left
      intro joinSplit member
      obtain ⟨oldBound, newBound⟩ := within joinSplit member
      have maximumBelowSignInt : (Int.ofNat maxMoney) < 9_223_372_036_854_775_808 := by
        exact Int.ofNat_lt.2 maximumBelowSign
      have oldMoney : Zcash.Pools.Sprout.Wire.sourceMonetary (Int.ofNat maxMoney)
          joinSplit.vpubOld = true := by
        exact decide_eq_true (Int.ofNat_le.2 oldBound)
      have newMoney : Zcash.Pools.Sprout.Wire.sourceMonetary (Int.ofNat maxMoney)
          joinSplit.vpubNew = true := by
        exact decide_eq_true (Int.ofNat_le.2 newBound)
      simpa [sourceJoinSplit, nativeJoinSplit] using
        Zcash.Pools.Sprout.Wire.sourceFields_eq_nativeFields_of_monetary
          (Int.ofNat maxMoney) maximumBelowSignInt joinSplit oldMoney newMoney

/-- Under a money-domain premise, the complete unsigned source record is equal
to the complete C++-compatible record. Outside that premise no such equality is
asserted. -/
theorem sourceFields_eq_fields (maxMoney : Nat)
    (maximumBelowSign : maxMoney < 9_223_372_036_854_775_808)
    (digest : Digest) (cursor : Cursor) (view : Zcash.Transaction.Legacy.View)
    (bounded : view.outputs.length ≤ UInt32.size) (within : AmountsWithin maxMoney view) :
    sourceFields digest cursor view bounded = fields digest cursor view bounded := by
  unfold sourceFields fields
  rw [sourceJoinSplits_eq_nativeJoinSplits maxMoney maximumBelowSign view within]

/-- An exact unsigned source-record derivation becomes the native-compatible
source relation only under the explicit amount-domain premise. -/
theorem SourceAmountDerivedFrom.toDerivedFrom {digest : Digest} {cursor : Cursor}
    {tx : Transaction} {view : Zcash.Transaction.Legacy.View} (maxMoney : Nat)
    (maximumBelowSign : maxMoney < 9_223_372_036_854_775_808)
    (within : AmountsWithin maxMoney view) (source : SourceAmountDerivedFrom digest cursor tx view) :
    DerivedFrom digest cursor tx view := by
  rcases source with ⟨wire, bounded, equal⟩
  refine ⟨wire, bounded, ?_⟩
  calc
    tx = sourceFields digest cursor view bounded := equal
    _ = fields digest cursor view bounded :=
      sourceFields_eq_fields maxMoney maximumBelowSign digest cursor view bounded within

/-- Replacing an exact transaction slice by its occurrence in a block requires
an explicit framing/index hypothesis. This does not prove block decoding. -/
theorem check_atBlockIndex_iff (framing : BlockFraming) (digest : Digest) (raw : ByteArray)
    (index : Nat) (span : Span) (native tx : Transaction) (framed : framing raw index span) :
    check digest ⟨raw, span.start, span.stop⟩ native = .ok tx ↔
      AtBlockIndex framing digest raw index span tx ∧ native = tx := by
  rw [check_iff]
  simp [AtBlockIndex, framed]

end Zcash.Validation.Historical.LegacyProjection
