module

public import Zcash.Pools.Sprout.Wire.Proofs
public import Zcash.Pools.Sprout.Groth16Wire.Proofs
public import Zcash.Transaction.Supported.Proofs
public import Zcash.Validation.Historical.SupportedProjectionExec
public import Zcash.Validation.Historical.LegacyProjectionProofs

@[expose] public section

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
      by_cases domain : Zcash.Transaction.Identity.PreV5.IdentityDomain actual
      · by_cases bounded : actual.outputs.length ≤ UInt32.size
        · constructor
          · intro decoded
            have equal : fields digest cursor actual domain bounded = tx ∧ actual = view := by
              simpa [domain, bounded] using decoded
            rcases equal with ⟨rfl, rfl⟩
            exact ⟨domain, rfl, bounded, rfl⟩
          · rintro ⟨foundDomain, equal, _, rfl⟩
            cases equal
            simp [domain, bounded]
        · constructor
          · simp [domain, bounded]
          · rintro ⟨_, equal, found, _⟩
            cases equal
            exact (bounded found).elim
      · constructor
        · simp [domain]
        · rintro ⟨foundDomain, equal, _, _⟩
          cases equal
          exact (domain foundDomain).elim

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
  rcases source with ⟨domain, wire, bounded, rfl⟩
  have valid := wire.advances.1
  refine ⟨?_, ?_, ?_⟩
  · unfold Span.extract Zcash.Validation.Historical.LegacyProjection.originalBytes
    rw [wire.cursor_eq, wire.start_eq, wire.stop_eq]
  · cases view with
    | legacy body => rfl
    | v3 body => rfl
    | v4 body => rfl
    | v5 body =>
        simp [Zcash.Transaction.Identity.PreV5.IdentityDomain] at domain
    | v6 body =>
        simp [Zcash.Transaction.Identity.PreV5.IdentityDomain] at domain
  · cases view with
    | legacy body =>
        simp [fields, fieldsWithJoinSplits,
          Zcash.Validation.Historical.LegacyProjection.fieldsWithComponents,
          Zcash.Validation.Historical.LegacyProjection.originalBytes, Nat.min_eq_left valid.2]
    | v3 body =>
        simp [fields, fieldsWithJoinSplits,
          Zcash.Validation.Historical.LegacyProjection.fieldsWithComponents,
          Zcash.Validation.Historical.LegacyProjection.originalBytes, Nat.min_eq_left valid.2]
    | v4 body =>
        simp [fields, fieldsWithJoinSplits,
          Zcash.Validation.Historical.LegacyProjection.fieldsWithComponents,
          Zcash.Validation.Historical.LegacyProjection.originalBytes, Nat.min_eq_left valid.2]
    | v5 body =>
        simp [Zcash.Transaction.Identity.PreV5.IdentityDomain] at domain
    | v6 body =>
        simp [Zcash.Transaction.Identity.PreV5.IdentityDomain] at domain

/-- Retained V3 discriminators and expiry are exactly the selected source
fields; the projection does not synthesize a branch ID or authorization digest. -/
theorem v3_fields_binding {digest : Digest} {cursor : Cursor} {tx : Transaction}
    {view : Zcash.Transaction.V3.View}
    (source : DerivedFrom digest cursor tx (.v3 view)) :
    tx.version = Int.ofNat view.version.raw ∧ tx.overwintered = view.version.overwintered ∧
      tx.versionGroupId = view.groupId.toNat ∧ tx.expiryHeight = view.expiryHeight.toNat ∧
      tx.consensusBranchId = none ∧ tx.authDigest = none := by
  rcases source with ⟨_, _, _, rfl⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Embedding either V1 or effective-V2 into the supported union leaves its
native-compatible historical projection unchanged. -/
theorem legacy_fields_preserved (digest : Digest) (cursor : Cursor)
    (view : Zcash.Transaction.Legacy.View)
    (bounded : (Zcash.Transaction.Supported.View.legacy view).outputs.length ≤ UInt32.size) :
    fields digest cursor (.legacy view)
      (by simp [Zcash.Transaction.Identity.PreV5.IdentityDomain]) bounded =
      Zcash.Validation.Historical.LegacyProjection.fields digest cursor view
        (by simpa [Zcash.Transaction.Supported.View.outputs] using bounded) := by
  cases view <;> rfl

/-- The same V1/effective-V2 embedding leaves the unsigned-source historical
projection unchanged. -/
theorem legacy_sourceFields_preserved (digest : Digest) (cursor : Cursor)
    (view : Zcash.Transaction.Legacy.View)
    (bounded : (Zcash.Transaction.Supported.View.legacy view).outputs.length ≤ UInt32.size) :
    sourceFields digest cursor (.legacy view)
      (by simp [Zcash.Transaction.Identity.PreV5.IdentityDomain]) bounded =
      Zcash.Validation.Historical.LegacyProjection.sourceFields digest cursor view
        (by simpa [Zcash.Transaction.Supported.View.outputs] using bounded) := by
  cases view <;> rfl

/-- V3's native-compatible branch remains the pre-V4 component construction,
with its established empty Sapling components. -/
theorem v3_fields_preserved (digest : Digest) (cursor : Cursor)
    (view : Zcash.Transaction.V3.View)
    (bounded : (Zcash.Transaction.Supported.View.v3 view).outputs.length ≤ UInt32.size) :
    fields digest cursor (.v3 view)
      (by simp [Zcash.Transaction.Identity.PreV5.IdentityDomain]) bounded =
      Zcash.Validation.Historical.LegacyProjection.fieldsWithComponents digest cursor view.version
        view.groupId.toNat view.expiryHeight.toNat view.lockTime view.inputs view.outputs
        (view.joinSplits.map Zcash.Validation.Historical.LegacyProjection.nativeJoinSplit)
        0 [] [] (by simpa [Zcash.Transaction.Supported.View.outputs] using bounded) := rfl

/-- V3's unsigned-source branch likewise retains its established component
construction, differing only in the named Sprout amount adapter. -/
theorem v3_sourceFields_preserved (digest : Digest) (cursor : Cursor)
    (view : Zcash.Transaction.V3.View)
    (bounded : (Zcash.Transaction.Supported.View.v3 view).outputs.length ≤ UInt32.size) :
    sourceFields digest cursor (.v3 view)
      (by simp [Zcash.Transaction.Identity.PreV5.IdentityDomain]) bounded =
      Zcash.Validation.Historical.LegacyProjection.fieldsWithComponents digest cursor view.version
        view.groupId.toNat view.expiryHeight.toNat view.lockTime view.inputs view.outputs
        (view.joinSplits.map Zcash.Validation.Historical.LegacyProjection.sourceJoinSplit)
        0 [] [] (by simpa [Zcash.Transaction.Supported.View.outputs] using bounded) := rfl

/-- The V1 and effective-V2 selected branches retain the empty Sapling
components established by the common constructor. -/
theorem legacy_fields_sapling_defaults {digest : Digest} {cursor : Cursor}
    {tx : Transaction} {view : Zcash.Transaction.Legacy.View}
    (source : DerivedFrom digest cursor tx (.legacy view)) :
    tx.saplingBalance = 0 ∧ tx.saplingSpends = [] ∧ tx.saplingCommitments = [] := by
  rcases source with ⟨_, _, _, rfl⟩
  exact ⟨rfl, rfl, rfl⟩

/-- V3's pre-Sapling record projection keeps the original empty Sapling
components while retaining its group and expiry source fields. -/
theorem v3_sapling_defaults {digest : Digest} {cursor : Cursor}
    {tx : Transaction} {view : Zcash.Transaction.V3.View}
    (source : DerivedFrom digest cursor tx (.v3 view)) :
    tx.saplingBalance = 0 ∧ tx.saplingSpends = [] ∧ tx.saplingCommitments = [] := by
  rcases source with ⟨_, _, _, rfl⟩
  exact ⟨rfl, rfl, rfl⟩

/-- The unsigned-source V1/effective-V2 projection has the same established
empty Sapling components. -/
theorem legacy_sourceFields_sapling_defaults {digest : Digest} {cursor : Cursor}
    {tx : Transaction} {view : Zcash.Transaction.Legacy.View}
    (source : SourceAmountDerivedFrom digest cursor tx (.legacy view)) :
    tx.saplingBalance = 0 ∧ tx.saplingSpends = [] ∧ tx.saplingCommitments = [] := by
  rcases source with ⟨_, _, _, rfl⟩
  exact ⟨rfl, rfl, rfl⟩

/-- V3's unsigned-source projection also preserves the empty Sapling
components established before V4. -/
theorem v3_sourceFields_sapling_defaults {digest : Digest} {cursor : Cursor}
    {tx : Transaction} {view : Zcash.Transaction.V3.View}
    (source : SourceAmountDerivedFrom digest cursor tx (.v3 view)) :
    tx.saplingBalance = 0 ∧ tx.saplingSpends = [] ∧ tx.saplingCommitments = [] := by
  rcases source with ⟨_, _, _, rfl⟩
  exact ⟨rfl, rfl, rfl⟩

/-- V4's native-compatible projection retains every consensus-relevant
transparent, Sprout, and Sapling component directly from its source view. -/
theorem v4_fields_binding {digest : Digest} {cursor : Cursor} {tx : Transaction}
    {view : Zcash.Transaction.V4.View}
    (source : DerivedFrom digest cursor tx (.v4 view)) :
    tx.version = Int.ofNat view.version.raw ∧ tx.overwintered = view.version.overwintered ∧
      tx.versionGroupId = view.groupId.toNat ∧ tx.expiryHeight = view.expiryHeight.toNat ∧
      tx.lockTime = view.lockTime.toNat ∧
      tx.inputs = (view.inputs.map fun input =>
        { point := input.previousOutput
          sequence := input.sequence.toNat
          scriptSig := input.scriptSig.extract cursor.bytes }) ∧
      tx.outputs = (view.outputs.map fun output =>
        { value := output.value
          scriptPubKey := output.scriptPubKey.extract cursor.bytes }) ∧
      tx.joinSplits = view.joinSplits.map Zcash.Pools.Sprout.Groth16Wire.nativeFields ∧
      tx.saplingBalance = view.saplingBalance ∧
      tx.saplingSpends = view.spends.map (fun spend => ⟨spend.anchor, spend.nullifier⟩) ∧
      tx.saplingCommitments = view.saplingOutputs.map (fun output => output.cmu) ∧
      tx.consensusBranchId = none ∧ tx.authDigest = none ∧
      tx.orchard = none ∧ tx.ironwood = none := by
  rcases source with ⟨_, _, _, rfl⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The V4 unsigned-source record differs from the native-compatible record
only in its explicitly named Groth16 Sprout amount adapter. Its signed Sapling
balance is retained directly in both projections. -/
theorem v4_source_fields_binding {digest : Digest} {cursor : Cursor} {tx : Transaction}
    {view : Zcash.Transaction.V4.View}
    (source : SourceAmountDerivedFrom digest cursor tx (.v4 view)) :
    tx.joinSplits = view.joinSplits.map Zcash.Pools.Sprout.Groth16Wire.sourceFields ∧
      tx.saplingBalance = view.saplingBalance ∧
      tx.saplingSpends = view.spends.map (fun spend => ⟨spend.anchor, spend.nullifier⟩) ∧
      tx.saplingCommitments = view.saplingOutputs.map (fun output => output.cmu) := by
  rcases source with ⟨_, _, _, rfl⟩
  exact ⟨rfl, rfl, rfl, rfl⟩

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
  | v4 body =>
      apply List.map_congr_left
      intro joinSplit member
      obtain ⟨oldBound, newBound⟩ := within joinSplit member
      have maximumBelowSignInt : (Int.ofNat maxMoney) < 9_223_372_036_854_775_808 := by
        exact Int.ofNat_lt.2 maximumBelowSign
      have oldMoney : Zcash.Pools.Sprout.Groth16Wire.sourceMonetary (Int.ofNat maxMoney)
          joinSplit.vpubOld = true := by
        exact decide_eq_true (Int.ofNat_le.2 oldBound)
      have newMoney : Zcash.Pools.Sprout.Groth16Wire.sourceMonetary (Int.ofNat maxMoney)
          joinSplit.vpubNew = true := by
        exact decide_eq_true (Int.ofNat_le.2 newBound)
      simpa [sourceJoinSplits, nativeJoinSplits] using
        Zcash.Pools.Sprout.Groth16Wire.sourceFields_eq_nativeFields_of_monetary
          (Int.ofNat maxMoney) maximumBelowSignInt joinSplit oldMoney newMoney
  | v5 _ => rfl
  | v6 _ => rfl

/-- Under the source-money premise, the complete unsigned source record equals
the C++-compatible record. -/
theorem sourceFields_eq_fields (maxMoney : Nat)
    (maximumBelowSign : maxMoney < 9_223_372_036_854_775_808)
    (digest : Digest) (cursor : Cursor) (view : Zcash.Transaction.Supported.View)
    (domain : Zcash.Transaction.Identity.PreV5.IdentityDomain view)
    (bounded : view.outputs.length ≤ UInt32.size) (within : AmountsWithin maxMoney view) :
    sourceFields digest cursor view domain bounded = fields digest cursor view domain bounded := by
  unfold sourceFields fields
  rw [sourceJoinSplits_eq_nativeJoinSplits maxMoney maximumBelowSign view within]

/-- An exact unsigned source derivation becomes the C++-compatible source
relation only under the explicit amount-domain premise. -/
theorem SourceAmountDerivedFrom.toDerivedFrom {digest : Digest} {cursor : Cursor}
    {tx : Transaction} {view : Zcash.Transaction.Supported.View} (maxMoney : Nat)
    (maximumBelowSign : maxMoney < 9_223_372_036_854_775_808)
    (within : AmountsWithin maxMoney view) (source : SourceAmountDerivedFrom digest cursor tx view) :
    DerivedFrom digest cursor tx view := by
  rcases source with ⟨domain, wire, bounded, equal⟩
  refine ⟨domain, wire, bounded, ?_⟩
  calc
    tx = sourceFields digest cursor view domain bounded := equal
    _ = fields digest cursor view domain bounded :=
      sourceFields_eq_fields maxMoney maximumBelowSign digest cursor view domain bounded within

/-- Replacing an exact transaction slice by a block occurrence requires an
explicit framing/index premise. -/
theorem check_atBlockIndex_iff (framing : BlockFraming) (digest : Digest) (raw : ByteArray)
    (index : Nat) (span : Span) (native tx : Transaction) (framed : framing raw index span) :
    check digest ⟨raw, span.start, span.stop⟩ native = .ok tx ↔
      AtBlockIndex framing digest raw index span tx ∧ native = tx := by
  rw [check_iff]
  simp [AtBlockIndex, framed]

end Zcash.Validation.Historical.SupportedProjection
