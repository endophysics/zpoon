module

import Zcash.Validation.Historical.Exec

namespace Tests.HistoricalLegacyVersionExecCap

open Zcash.Transaction.Historical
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

/-- The executable pre-Overwinter guard has no consensus upper cap at raw 2. -/
theorem legacy_version_exec_cap : validTransactionFormat .legacy false legacyAlias = true := by
  decide

end Tests.HistoricalLegacyVersionExecCap
