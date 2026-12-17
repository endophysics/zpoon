module

import Zcash.Upgrades.HistoricalShieldedLimits
meta import Zcash.Upgrades.HistoricalShieldedLimits

namespace Tests.HistoricalNu7Budgets

open Zcash.Transaction.Historical
open Zcash.Upgrades.Historical
open Zcash.Validation.Historical
open Zcash.Pools.Orchard.Historical

/-- These are supplied decoded-component cases, not raw-transaction or native
validation evidence. -/
private def suppliedComponentEvidence : String := "supplied-component-projection"

private def emptyProjection : Transaction :=
  ⟨0, 5, true, 0x26a7270a, 0, 0, 0, [], [], by decide,
    [], 0, [], [], none, none, none, none⟩

private def action : Action := ⟨0, 0⟩

private def outputOnlyBundle (actions : Nat) : Bundle :=
  ⟨false, true, 0, 0, List.replicate actions action, 0, false⟩

private def spendOnlyBundle (actions : Nat) : Bundle :=
  ⟨true, false, 0, 0, List.replicate actions action, 0, false⟩

private def saplingSpend : Zcash.Pools.Sapling.Spend := ⟨0, 0⟩

private def joinSplit : Zcash.Pools.Sprout.JoinSplit := ⟨0, 0, 0, (0, 0), (0, 0)⟩

private def suppliedProjection (orchard ironwood saplingSpends saplingOutputs joinSplits : Nat) :
    Transaction :=
  { emptyProjection with
    orchard := if orchard = 0 then none else some (outputOnlyBundle orchard)
    ironwood := if ironwood = 0 then none else some (spendOnlyBundle ironwood)
    saplingSpends := List.replicate saplingSpends saplingSpend
    saplingCommitments := List.replicate saplingOutputs 0
    joinSplits := List.replicate joinSplits joinSplit }

private def suppliedCoinbase (transaction : Transaction) : Transaction :=
  { transaction with inputs := [⟨⟨0, 0xffffffff⟩, 0, ByteArray.empty⟩] }

#guard suppliedComponentEvidence == "supplied-component-projection"


private def orchardLimit := suppliedProjection 330 0 0 0 0
private def orchardOneOver := suppliedProjection 331 0 0 0 0
#guard checkNu7ShieldedBudget [orchardLimit]
#guard !checkNu7ShieldedBudget [orchardOneOver]

private def ironwoodLimit := suppliedProjection 0 330 0 0 0
private def ironwoodOneOver := suppliedProjection 0 331 0 0 0
#guard checkNu7ShieldedBudget [ironwoodLimit]
#guard !checkNu7ShieldedBudget [ironwoodOneOver]

private def saplingLimit := suppliedProjection 0 0 150 150 0
private def saplingOneOver := suppliedProjection 0 0 151 150 0
#guard checkNu7ShieldedBudget [saplingLimit]
#guard !checkNu7ShieldedBudget [saplingOneOver]

private def joinSplitProjection := suppliedProjection 0 0 0 0 1
#guard (countNu7ShieldedBudget [joinSplitProjection]).sharedActions == 2
#guard !checkNu7ShieldedBudget [joinSplitProjection]

private def mixedLimit := suppliedProjection 80 70 90 90 0
private def mixedOneOver := suppliedProjection 80 70 90 91 0
#guard checkNu7ShieldedBudget [mixedLimit]
#guard !checkNu7ShieldedBudget [mixedOneOver]

private def aggregateLeft := suppliedProjection 200 0 0 0 0
private def aggregateRight := suppliedProjection 0 131 0 0 0
#guard checkNu7ShieldedBudget [aggregateLeft] && checkNu7ShieldedBudget [aggregateRight]
#guard !checkNu7ShieldedBudget [aggregateLeft, aggregateRight]

private def coinbaseLimit := suppliedCoinbase orchardLimit
private def coinbaseOneOver := suppliedCoinbase orchardOneOver
#guard isCoinbase coinbaseLimit
#guard checkNu7ShieldedBudget [coinbaseLimit]
#guard !checkNu7ShieldedBudget [coinbaseOneOver]

private def v4Transparent : Transaction :=
  { emptyProjection with version := 4, versionGroupId := 0x892f2085 }
private def v4Sapling : Transaction :=
  { v4Transparent with saplingSpends := [saplingSpend] }
private def v4Coinbase : Transaction := suppliedCoinbase v4Transparent
#guard !(validTransactionFormat .nu7 true v4Transparent)
#guard !(validTransactionFormat .nu7 true v4Sapling)
#guard !(validTransactionFormat .nu7 true v4Coinbase)

private def v6 : Transaction :=
  { emptyProjection with version := 6, versionGroupId := 0xd884b698 }
#guard validTransactionFormat .nu7 true emptyProjection
#guard validTransactionFormat .nu7 true v6
#guard !(validTransactionFormat .nu7 true { emptyProjection with overwintered := false })
#guard !(validTransactionFormat .nu7 true { emptyProjection with versionGroupId := 0xd884b698 })
#guard !(validTransactionFormat .nu7 true { v6 with overwintered := false })
#guard !(validTransactionFormat .nu7 true { v6 with versionGroupId := 0x26a7270a })

private def branchBoundV5 : Transaction :=
  { emptyProjection with consensusBranchId := some 7, authDigest := some 0 }
private def branchBoundV6 : Transaction :=
  { v6 with consensusBranchId := some 7, authDigest := some 0 }
#guard validBranch 7 branchBoundV5
#guard validBranch 7 branchBoundV6
example : branchBoundV5.joinSplits = [] :=
  validBranch_v5_v6_noJoinSplits (branch := 7) (transaction := branchBoundV5)
    ⟨rfl, Or.inl rfl⟩ (by decide)
example : branchBoundV6.joinSplits = [] :=
  validBranch_v5_v6_noJoinSplits (branch := 7) (transaction := branchBoundV6)
    ⟨rfl, Or.inr rfl⟩ (by decide)

end Tests.HistoricalNu7Budgets
