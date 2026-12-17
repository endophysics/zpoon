module

import Lean.Data.Json
import Zcash.Runtime.Historical.Protocol
import Zcash.Validation.Historical.Exec
import Zcash.Validation.Historical.Spec
meta import Zcash.Runtime.Historical.Protocol
meta import Zcash.Validation.Historical.Exec
meta import Zcash.Validation.Historical.Spec

open Lean

namespace Tests.HistoricalLegacyVersion

open Zcash.Network.Historical Zcash.Upgrades.Historical
open Zcash.Transaction.Historical
open Zcash.Validation.Historical

private def actualJoinSplit : Zcash.Pools.Sprout.JoinSplit :=
  ⟨0, 0, 0, (11, 12), (21, 22)⟩

/-- A supplied pre-Overwinter projection retains the raw header value. -/
private def legacy (raw : Int) : Transaction :=
  { hash := 1
    version := raw
    overwintered := false
    versionGroupId := 0
    expiryHeight := 0
    rawSize := 100
    lockTime := 0
    inputs := []
    outputs := []
    outputsBounded := by decide
    joinSplits := [actualJoinSplit]
    saplingBalance := 0
    saplingSpends := []
    saplingCommitments := [] }
private def legacyWithoutJoinSplits (raw : Int) : Transaction :=
  { legacy raw with joinSplits := [] }


private def flagged (raw : Int) (group : Nat) : Transaction :=
  { legacy raw with overwintered := true, versionGroupId := group, joinSplits := [] }
private def unflaggedV3 : Transaction := { flagged 3 0x03c48270 with overwintered := false }


private def modern (raw : Int) (group : Nat) : Transaction :=
  { flagged raw group with
    consensusBranchId := some (branchId .nu6_3)
    authDigest := some 2 }

private def modernV5 : Transaction := modern 5 0x26a7270a
private def modernV6 : Transaction := modern 6 0xd884b698
private def inertBundle : Zcash.Pools.Orchard.Historical.Bundle := ⟨false, false, 0, 0, [], 0, false⟩

/-- The declared lower-31-bit field domain is distinct from consensus admission. -/
theorem source_field_zero : SourceVersionField 0 := by
  exact ⟨by omega, by omega⟩

theorem source_field_maximum : SourceVersionField 2147483647 := by
  exact ⟨by omega, by omega⟩

example : ¬ SourceVersionField (-1) := by
  intro field
  unfold SourceVersionField at field
  omega

example : ¬ SourceVersionField 2147483648 := by
  intro field
  unfold SourceVersionField at field
  omega

/-- Zero has a layout interpretation, but no legacy consensus admission. -/
theorem source_effective_zero : SourceEffectiveVersion 0 false 0 := by
  exact ⟨⟨by omega, by omega⟩, by simp [Int.min_def]⟩

example : effectiveVersion? 0 false = some 0 := by decide
example : effectiveVersion? (-1) false = none ∧ effectiveVersion? 2147483648 true = none := by decide

/-- The two effective legacy layouts are selected independently of admission. -/
theorem source_effective_legacy_one : SourceEffectiveVersion 1 false 1 := by
  exact ⟨⟨by omega, by omega⟩, by simp [Int.min_def]⟩

theorem source_effective_legacy_two : SourceEffectiveVersion 2 false 2 := by
  exact ⟨⟨by omega, by omega⟩, by simp⟩

theorem source_effective_legacy_four : SourceEffectiveVersion 4 false 2 := by
  exact ⟨⟨by omega, by omega⟩, by simp [Int.min_def]⟩

theorem source_effective_legacy_five : SourceEffectiveVersion 5 false 2 := by
  exact ⟨⟨by omega, by omega⟩, by simp [Int.min_def]⟩

theorem source_effective_legacy_six : SourceEffectiveVersion 6 false 2 := by
  exact ⟨⟨by omega, by omega⟩, by simp [Int.min_def]⟩

theorem source_effective_flagged_six : SourceEffectiveVersion 6 true 6 := by
  exact ⟨⟨by omega, by omega⟩, rfl⟩

example : effectiveVersion? 1 false = some 1 ∧ effectiveVersion? 2 false = some 2 ∧
    effectiveVersion? 4 false = some 2 ∧ effectiveVersion? 5 false = some 2 ∧
    effectiveVersion? 6 false = some 2 ∧ effectiveVersion? 2147483646 false = some 2 ∧
    effectiveVersion? 6 true = some 6 := by
  decide

example : effectiveVersion? 6 false = some 2 ↔ SourceEffectiveVersion 6 false 2 :=
  effectiveVersion_eq_some_iff 6 false 2

/-- The raw field remains available to identity and serialization users. -/
example : (legacy 4).version = 4 ∧ (legacy 5).version = 5 ∧ (legacy 6).version = 6 := by
  exact ⟨rfl, rfl, rfl⟩

/-- These witnesses state the pre-Overwinter rule directly, without using the
executable/source refinement theorem. -/
theorem source_sprout_raw_one : SourceTransactionFormat .sprout (legacyWithoutJoinSplits 1) := by
  exact ⟨rfl, ⟨by decide, by decide⟩, rfl, rfl, rfl, rfl, rfl⟩

theorem source_sprout_raw_two : SourceTransactionFormat .sprout (legacy 2) := by
  exact ⟨rfl, ⟨by decide, by decide⟩, rfl, rfl, rfl, rfl, rfl⟩

theorem source_sprout_raw_four : SourceTransactionFormat .sprout (legacy 4) := by
  exact ⟨rfl, ⟨by decide, by decide⟩, rfl, rfl, rfl, rfl, rfl⟩

theorem source_sprout_raw_five : SourceTransactionFormat .sprout (legacy 5) := by
  exact ⟨rfl, ⟨by decide, by decide⟩, rfl, rfl, rfl, rfl, rfl⟩

theorem source_sprout_raw_six : SourceTransactionFormat .sprout (legacy 6) := by
  exact ⟨rfl, ⟨by decide, by decide⟩, rfl, rfl, rfl, rfl, rfl⟩

theorem source_sprout_raw_near_upper_bound : SourceTransactionFormat .sprout (legacy 2147483646) := by
  exact ⟨rfl, ⟨by decide, by decide⟩, rfl, rfl, rfl, rfl, rfl⟩

example : ¬ SourceTransactionFormat .sprout (legacy (-1)) := by
  simp [SourceTransactionFormat, legacy]

example : ¬ SourceTransactionFormat .sprout (legacy 0) := by
  simp [SourceTransactionFormat, legacy]

example : ¬ SourceTransactionFormat .sprout (legacy 2147483648) := by
  simp [SourceTransactionFormat, legacy]

example : ¬ SourceTransactionFormat .overwinter (legacy 4) := by
  simp [SourceTransactionFormat, legacy]
example : ¬ SourceTransactionFormat .overwinter unflaggedV3 := by
  simp [SourceTransactionFormat, unflaggedV3, flagged, legacy]

example : validTransactionFormat .overwinteredV3 false unflaggedV3 = false := by
  decide


example : validTransactionFormat .legacy false (legacyWithoutJoinSplits 1) = true ∧
    validTransactionFormat .legacy false (legacy 2) = true ∧
    validTransactionFormat .legacy false (legacy 4) = true ∧
    validTransactionFormat .legacy false (legacy 5) = true ∧
    validTransactionFormat .legacy false (legacy 6) = true ∧
    validTransactionFormat .legacy false (legacy 2147483646) = true := by
  decide

example : validTransactionFormat .legacy false (legacy (-1)) = false ∧
    validTransactionFormat .legacy false (legacy 0) = false ∧
    validTransactionFormat .legacy false (legacy 2147483648) = false := by
  decide

/-- Numeric aliases for V5/V6 remain legacy when their flag is clear, including
an actual JoinSplit that modern authorization would forbid. -/
theorem source_legacy_raw_five_branch : SourceBranchAuthorization .sprout (legacy 5) := by
  simp [SourceBranchAuthorization, SourceModernAuthorization, legacy]

theorem source_legacy_raw_six_branch : SourceBranchAuthorization .sprout (legacy 6) := by
  simp [SourceBranchAuthorization, SourceModernAuthorization, legacy]
example : ¬ SourceModernAuthorization (legacy 4) ∧ ¬ SourceModernAuthorization (legacy 5) ∧
    ¬ SourceModernAuthorization (legacy 6) := by
  simp [SourceModernAuthorization, legacy]


example : (legacy 5).usesModernAuthorization = false ∧
    (legacy 6).usesModernAuthorization = false ∧
    validBranch (branchId .sprout) (legacy 5) = true ∧
    validBranch (branchId .sprout) (legacy 6) = true := by
  decide

example : (legacy 5).usesModernAuthorization = true ↔ SourceModernAuthorization (legacy 5) :=
  usesModernAuthorization_iff_source (legacy 5)

example : ¬ SourceBranchAuthorization .sprout { legacy 6 with ironwood := some inertBundle } := by
  simp [SourceBranchAuthorization, SourceModernAuthorization, legacy, inertBundle]
example : validBranch (branchId .sprout) { legacy 6 with ironwood := some inertBundle } = false := by
  decide


private def rawFourWithSapling : Transaction := { legacy 4 with saplingBalance := 1 }

example : ¬ SourceTransactionFormat .sprout rawFourWithSapling := by
  simp [SourceTransactionFormat, rawFourWithSapling, legacy]

example : validTransactionFormat .legacy false rawFourWithSapling = false := by
  decide

/-- Flagged formats retain their own exact version, group, branch, and digest
requirements. -/
theorem source_flagged_v3 : SourceTransactionFormat .overwinter (flagged 3 0x03c48270) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem source_flagged_v4 : SourceTransactionFormat .sapling (flagged 4 0x892f2085) := by
  exact ⟨rfl, rfl, rfl⟩

theorem source_flagged_v5 : SourceTransactionFormat .nu5 modernV5 := by
  exact ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩

theorem source_flagged_v6 : SourceTransactionFormat .nu6_3 modernV6 := by
  exact ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
theorem source_flagged_v5_is_modern : SourceModernAuthorization modernV5 := by
  exact ⟨rfl, Or.inl rfl⟩

theorem source_flagged_v6_is_modern : SourceModernAuthorization modernV6 := by
  exact ⟨rfl, Or.inr rfl⟩


theorem source_flagged_v5_branch : SourceBranchAuthorization .nu6_3 modernV5 := by
  simp [SourceBranchAuthorization, SourceModernAuthorization, modernV5, modern, flagged, legacy]

theorem source_flagged_v6_branch : SourceBranchAuthorization .nu6_3 modernV6 := by
  simp [SourceBranchAuthorization, SourceModernAuthorization, modernV6, modern, flagged, legacy]

example : modernV5.usesModernAuthorization = true ∧ modernV6.usesModernAuthorization = true ∧
    validBranch (branchId .nu6_3) modernV5 = true ∧ validBranch (branchId .nu6_3) modernV6 = true := by
  decide
example : ¬ SourceBranchAuthorization .nu6_3 { modernV5 with consensusBranchId := none } ∧
    ¬ SourceBranchAuthorization .nu6_3 { modernV5 with authDigest := none } := by
  simp [SourceBranchAuthorization, SourceModernAuthorization, modernV5, modern, flagged, legacy]

example : validBranch (branchId .nu6_3) { modernV5 with consensusBranchId := none } = false ∧
    validBranch (branchId .nu6_3) { modernV5 with authDigest := none } = false := by
  decide


example : ¬ SourceTransactionFormat .nu6_3 { modernV5 with versionGroupId := 0 } := by
  simp [SourceTransactionFormat, modernV5, modern, flagged, legacy]

example : validBranch (branchId .nu6_3) { modernV5 with joinSplits := [actualJoinSplit] } = false := by
  decide

/-- The DTO decoder preserves a legacy alias rather than normalizing its header. -/
private def dtoSix (flag : Bool) (extra : List (String × Json) := []) : Json := Json.mkObj ([
  ("hash", .str "0000000000000000000000000000000000000000000000000000000000000000"),
  ("version", toJson (6 : Int)),
  ("overwintered", toJson flag),
  ("versionGroupId", toJson (if flag then 0xd884b698 else 0 : Nat)),
  ("expiryHeight", toJson 0),
  ("rawSize", toJson 100),
  ("lockTime", toJson 0),
  ("inputs", .arr #[]),
  ("outputs", .arr #[]),
  ("joinSplits", .arr #[]),
  ("saplingBalance", toJson (0 : Int)),
  ("saplingSpends", .arr #[]),
  ("saplingCommitments", .arr #[])] ++ extra)

#guard match Zcash.Runtime.Historical.Protocol.decodeTransactionProjection (dtoSix false) with
  | .ok transaction => transaction.version == 6 && !transaction.overwintered
  | .error _ => false

private def dtoIronwood : List (String × Json) := [
  ("ironwood", Json.mkObj [
    ("enableSpends", toJson false),
    ("enableOutputs", toJson false),
    ("enableCrossAddress", toJson false),
    ("valueBalance", toJson (0 : Int)),
    ("anchor", .str "0000000000000000000000000000000000000000000000000000000000000000"),
    ("actions", .arr #[]),
    ("proofLength", toJson 0)])]

#guard match Zcash.Runtime.Historical.Protocol.decodeTransactionProjection (dtoSix false dtoIronwood) with
  | .ok _ => false
  | .error _ => true

#guard match Zcash.Runtime.Historical.Protocol.decodeTransactionProjection (dtoSix true dtoIronwood) with
  | .ok transaction => transaction.ironwood.isSome
  | .error _ => false

end Tests.HistoricalLegacyVersion
