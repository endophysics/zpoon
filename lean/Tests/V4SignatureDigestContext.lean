module

import Zcash.Validation.Historical.V4SignatureDigestProofs

namespace Tests.V4SignatureDigestContext

open Zcash.Upgrades.Historical
open Zcash.Validation.Historical
open Zcash.Validation.Historical.V4SignatureDigest

private def v3 : Transaction :=
  { hash := Zcash.Types.Hash32.zero
    version := 3
    overwintered := true
    versionGroupId := 0x03c48270
    expiryHeight := 0
    rawSize := 0
    lockTime := 0
    inputs := []
    outputs := []
    outputsBounded := by decide
    joinSplits := []
    saplingBalance := 0
    saplingSpends := []
    saplingCommitments := [] }

private def v4 : Transaction :=
  { hash := Zcash.Types.Hash32.zero
    version := 4
    overwintered := true
    versionGroupId := Zcash.Transaction.V4.saplingV4GroupId.toNat
    expiryHeight := 0
    rawSize := 0
    lockTime := 0
    inputs := []
    outputs := []
    outputsBounded := by decide
    joinSplits := []
    saplingBalance := 0
    saplingSpends := []
    saplingCommitments := [] }

private def v5 : Transaction :=
  { v4 with version := 5, versionGroupId := 0x26a7270a }

-- These are all and only the policy-selected pre-NU7 eras that admit V4.
example :
    SourceTransactionFormat .sapling v4 ∧ SourceTransactionFormat .blossom v4 ∧
      SourceTransactionFormat .heartwood v4 ∧ SourceTransactionFormat .canopy v4 ∧
        SourceTransactionFormat .nu5 v4 ∧ SourceTransactionFormat .nu6 v4 ∧
          SourceTransactionFormat .nu6_1 v4 ∧ SourceTransactionFormat .nu6_2 v4 ∧
            SourceTransactionFormat .nu6_3 v4 := by
  simp [SourceTransactionFormat, v4, Zcash.Transaction.V4.saplingV4GroupId]

example : ¬ SourceTransactionFormat .overwinter v4 := by
  simp [SourceTransactionFormat, v4]

example : SourceTransactionFormat .overwinter v3 ∧ ¬ SourceTransactionFormat .sapling v3 := by
  simp [SourceTransactionFormat, v3]

-- V4 and V5 coexist through every post-NU5 historical era; NU7 retires
-- V4 without the digest adapter maintaining a second policy table.
example :
    (SourceTransactionFormat .nu5 v4 ∧ SourceTransactionFormat .nu5 v5) ∧
      (SourceTransactionFormat .nu6 v4 ∧ SourceTransactionFormat .nu6 v5) ∧
        (SourceTransactionFormat .nu6_1 v4 ∧ SourceTransactionFormat .nu6_1 v5) ∧
          (SourceTransactionFormat .nu6_2 v4 ∧ SourceTransactionFormat .nu6_2 v5) ∧
            (SourceTransactionFormat .nu6_3 v4 ∧ SourceTransactionFormat .nu6_3 v5) := by
  simp [SourceTransactionFormat, v4, v5, Zcash.Transaction.V4.saplingV4GroupId]

example : ¬ SourceTransactionFormat .nu7 v4 ∧ SourceTransactionFormat .nu7 v5 := by
  simp [SourceTransactionFormat, v4, v5, Zcash.Transaction.V4.saplingV4GroupId]

-- The historical source domain rejects a nonzero V4 encoded Sapling balance
-- when both action collections are absent, before digest use can qualify it.
example (consensus : Zcash.Network.Historical.Consensus) :
    ¬ SourceSaplingBalance consensus { v4 with saplingBalance := 1 } := by
  simp [SourceSaplingBalance, v4]

-- The transparent suffix byte is retained by zero extension rather than mode
-- normalization, while transaction-wide authorization remains a no-input ALL
-- context independent of a Spend ordinal.
example (prepared : Prepared) (suffix : UInt8) (index : Nat) (script : ByteArray)
    (resolved : Output) :
    (transparentContext prepared suffix index script resolved).rawHashType.toNat = suffix.toNat :=
  transparentContext_rawHashType_toNat prepared suffix index script resolved

example (prepared : Prepared) :
    (authorizationContext prepared).rawHashType = UInt32.ofNat 1 ∧
      (authorizationContext prepared).target = .noTransparentInput :=
  authorizationContext_all_noTransparentInput prepared

end Tests.V4SignatureDigestContext
