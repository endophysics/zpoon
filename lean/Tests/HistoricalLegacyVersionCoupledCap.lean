module

import Zcash.Validation.Historical.Spec

namespace Tests.HistoricalLegacyVersionCoupledCap

open Zcash.Network.Historical
open Zcash.Validation.Historical

private def legacyAlias : Transaction :=
  { hash := 1
    version := 4
    overwintered := false
    versionGroupId := 0
    expiryHeight := 0
    rawSize := 100
    lockTime := 0
    inputs := []
    outputs := []
    outputsBounded := by decide
    joinSplits := []
    saplingBalance := 0
    saplingSpends := []
    saplingCommitments := [] }

/-- Direct pinned-rule witness: raw 4 is a positive pre-Overwinter field, not
an executable refinement consequence. -/
theorem legacy_version_coupled_cap : SourceTransactionFormat .sprout legacyAlias := by
  exact ⟨rfl, (by decide : 0 < (4 : Int) ∧ (4 : Int) < 2147483648), rfl, rfl, rfl, rfl, rfl⟩

end Tests.HistoricalLegacyVersionCoupledCap
