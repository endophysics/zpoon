import Zcash.Pools.Sprout.Wire.Proofs
import Zcash.Transaction.Supported.Proofs
import Zcash.Validation.Historical.SupportedProjectionExec
import Zcash.Validation.Historical.LegacyProjectionProofs

namespace Zcash.Validation.Historical.SupportedProjection

open Zcash.Encoding.Fields (Cursor Span)
open Zcash.Transaction

attribute [local simp] bind pure Except.bind Except.pure Except.mapError

/-- Exact parsing derives the independent selected-format view and complete
C++-compatible historical record in both directions, subject only to the
historical output-ordinal capacity. -/
theorem decodeExact_iff (digest : Digest) (cursor : Cursor) (tx : Transaction)
    (view : Zcash.Transaction.Supported.View) :
    decodeExact digest cursor = .ok (tx, view) ↔ DerivedFrom digest cursor tx view := by
  unfold decodeExact DerivedFrom
  rw [← Zcash.Transaction.Supported.decodeExact_view_iff]
  cases parsed : Zcash.Transaction.Supported.decodeExact cursor with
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

/-- Native acceptance is exactly equality with a complete independently derived
record; native fields never supply the returned record. -/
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

/-- The source view, transaction-ID preimage, and recorded size refer to the
exact restricted selected-format transaction interval. -/
theorem original_binding {digest : Digest} {cursor : Cursor} {tx : Transaction}
    {view : Zcash.Transaction.Supported.View} (source : DerivedFrom digest cursor tx view) :
    view.span.extract view.cursor.bytes =
        Zcash.Validation.Historical.LegacyProjection.originalBytes cursor ∧
      tx.hash = digest (Zcash.Validation.Historical.LegacyProjection.originalBytes cursor) ∧
      tx.rawSize = (Zcash.Validation.Historical.LegacyProjection.originalBytes cursor).size := by
  rcases source with ⟨wire, bounded, rfl⟩
  have valid := wire.advances.1
  refine ⟨?_, ?_, ?_⟩
  · unfold Span.extract Zcash.Validation.Historical.LegacyProjection.originalBytes
    rw [wire.cursor_eq, wire.start_eq, wire.stop_eq]
  · cases view <;> rfl
  · cases view <;>
      simp [fields, fieldsWithJoinSplits,
        Zcash.Validation.Historical.LegacyProjection.fieldsWithComponents,
        Zcash.Validation.Historical.LegacyProjection.originalBytes, Nat.min_eq_left valid.2]

/-- Retained V3 discriminators and expiry are exactly the selected source
fields; the projection does not synthesize a branch ID or authorization digest. -/
theorem v3_fields_binding {digest : Digest} {cursor : Cursor} {tx : Transaction}
    {view : Zcash.Transaction.V3.View}
    (source : DerivedFrom digest cursor tx (.v3 view)) :
    tx.version = Int.ofNat view.version.raw ∧ tx.overwintered = view.version.overwintered ∧
      tx.versionGroupId = view.groupId.toNat ∧ tx.expiryHeight = view.expiryHeight.toNat ∧
      tx.consensusBranchId = none ∧ tx.authDigest = none := by
  rcases source with ⟨_, bounded, rfl⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Each retained raw public value agrees with the named C++-compatible amount
only under an explicit unsigned source-money premise. -/
theorem sourceJoinSplits_eq_nativeJoinSplits (maxMoney : Nat)
    (maximumBelowSign : maxMoney < 9_223_372_036_854_775_808)
    (view : Zcash.Transaction.Supported.View) (within : AmountsWithin maxMoney view) :
    sourceJoinSplits view = nativeJoinSplits view := by
  cases view with
  | legacy body =>
      exact Zcash.Validation.Historical.LegacyProjection.sourceJoinSplits_eq_nativeJoinSplits
        maxMoney maximumBelowSign body within
  | v3 body =>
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
      simpa [sourceJoinSplits, nativeJoinSplits,
        Zcash.Validation.Historical.LegacyProjection.sourceJoinSplit,
        Zcash.Validation.Historical.LegacyProjection.nativeJoinSplit] using
        Zcash.Pools.Sprout.Wire.sourceFields_eq_nativeFields_of_monetary
          (Int.ofNat maxMoney) maximumBelowSignInt joinSplit oldMoney newMoney

/-- Under the source-money premise, the complete unsigned source record equals
the C++-compatible record. -/
theorem sourceFields_eq_fields (maxMoney : Nat)
    (maximumBelowSign : maxMoney < 9_223_372_036_854_775_808)
    (digest : Digest) (cursor : Cursor) (view : Zcash.Transaction.Supported.View)
    (bounded : view.outputs.length ≤ UInt32.size) (within : AmountsWithin maxMoney view) :
    sourceFields digest cursor view bounded = fields digest cursor view bounded := by
  unfold sourceFields fields
  rw [sourceJoinSplits_eq_nativeJoinSplits maxMoney maximumBelowSign view within]

/-- An exact unsigned source derivation becomes the C++-compatible source
relation only under the explicit amount-domain premise. -/
theorem SourceAmountDerivedFrom.toDerivedFrom {digest : Digest} {cursor : Cursor}
    {tx : Transaction} {view : Zcash.Transaction.Supported.View} (maxMoney : Nat)
    (maximumBelowSign : maxMoney < 9_223_372_036_854_775_808)
    (within : AmountsWithin maxMoney view) (source : SourceAmountDerivedFrom digest cursor tx view) :
    DerivedFrom digest cursor tx view := by
  rcases source with ⟨wire, bounded, equal⟩
  refine ⟨wire, bounded, ?_⟩
  calc
    tx = sourceFields digest cursor view bounded := equal
    _ = fields digest cursor view bounded :=
      sourceFields_eq_fields maxMoney maximumBelowSign digest cursor view bounded within

/-- Replacing an exact transaction slice by a block occurrence requires an
explicit framing/index premise. -/
theorem check_atBlockIndex_iff (framing : BlockFraming) (digest : Digest) (raw : ByteArray)
    (index : Nat) (span : Span) (native tx : Transaction) (framed : framing raw index span) :
    check digest ⟨raw, span.start, span.stop⟩ native = .ok tx ↔
      AtBlockIndex framing digest raw index span tx ∧ native = tx := by
  rw [check_iff]
  simp [AtBlockIndex, framed]

end Zcash.Validation.Historical.SupportedProjection
