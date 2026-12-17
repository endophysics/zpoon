module

import Lean.Data.Json
import Tests.HistoricalLegacyDifficulty
import Tests.HistoricalNu7AccountingMutationFixtures
import Zcash.Chain.Historical.Spec
import Zcash.Header.Historical.Exec
import Zcash.Upgrades.HistoricalShieldedLimits
import Zcash.Validation.Historical.Exec
meta import Tests.HistoricalLegacyDifficulty
meta import Tests.HistoricalNu7AccountingMutationFixtures
meta import Zcash.Chain.Historical.Spec
meta import Zcash.Header.Historical.Exec
meta import Zcash.Upgrades.HistoricalShieldedLimits
meta import Zcash.Validation.Historical.Exec

namespace Tests.HistoricalNu7MutationDriver

open Lean
open Zcash.Accounting.Historical
open Zcash.Header.Historical
open Zcash.Transaction.Historical
open Zcash.Network.Historical
open Zcash.Upgrades.Historical
open Zcash.Validation.Historical
open Tests.HistoricalNu7AccountingMutationFixtures
open Tests.HistoricalLegacyDifficulty (expectedLegacyBits)

/-! Focused component observations for the existing adversarial campaign. They
use constructed source-level values and are not raw-block or native claims. -/
private def consensusWithNsm (initial : Int) (reissuance : Nat) : Consensus :=
  { countermodelConsensus with
    subsidy := {
      countermodelConsensus.subsidy with
      preBlossomHalvingInterval := 1_155_280
      postBlossomHalvingInterval := 2_310_560
      fundingPeriodLength := 48_136 }
    nu7 := some { initialNsmValueBalance := initial, nsmReissuanceHeight := reissuance } }

private def accountingConsensus : Consensus := consensusWithNsm 0 countermodelHeight

private def nsmRules : RewardRules := rewardsAt accountingConsensus countermodelHeight

private def parentReserve : Int :=
  (nsmFractionDenominator : Int) / (nsmFractionNumerator accountingConsensus : Int)

private def nsmResult (fees : Int) : Option (Int × NsmChange) :=
  checkedNsmAccounting nsmRules accountingConsensus countermodelHeight fees parentReserve

private def additionalIndependentOfCurrentFees : Bool :=
  match nsmResult 0, nsmResult 2 with
  | some (_, withoutFees), some (_, withFees) =>
      withoutFees.additionalSubsidy = withFees.additionalSubsidy
  | _, _ => false

private def minerFeeEntitled : Bool :=
  match nsmResult 2 with
  | none => false
  | some (subsidy, change) =>
      (checkedCoinbaseClaim nsmRules accountingConsensus countermodelHeight
        (subsidy + change.minerFees) 2 parentReserve).getD false

private def seedInstalledExactlyOnce : Bool :=
  let consensus := consensusWithNsm 10_000_000_000 countermodelHeight
  let rules := rewardsAt consensus 12
  match checkedNsmAccounting rules consensus 12 0 0 with
  | some (_, change) => change.childReserve = 10_000_000_000
  | none => false

private def headerConsensus : Consensus :=
  { accountingConsensus with
    pow := {
      equihashN := 200
      equihashK := 9
      powLimit := 262_144
      averagingWindow := 17
      maxAdjustUp := 16
      maxAdjustDown := 32
      preBlossomSpacing := 150
      postBlossomSpacing := 75
      noRetargeting := false
      minDifficultyAfterParentHeight := some 0 } }

private def headerFor (index : Nat) : HeaderRecord := {
  hash := 0
  time := 75 * index
  nBits := if index < 85 then 0x03010000 else 0x03020000
  work := 0 }

private def headerRecords : Array HeaderRecord :=
  (List.range historicalHeaderCapacity).toArray.map headerFor

private def usesNu7Window : Bool :=
  let parent := 11
  let candidateTime := 75 * (historicalHeaderCapacity - 1)
  expectedBitsAt headerConsensus parent headerRecords candidateTime !=
    expectedLegacyBits headerConsensus.pow (targetSpacingAt headerConsensus (parent + 1)) parent headerRecords candidateTime

private def emptyProjection : Transaction :=
  ⟨0, 5, true, 0x26a7270a, 0, 0, 0, [], [], by decide,
    [], 0, [], [], none, none, none, none⟩

private def action : Zcash.Pools.Orchard.Historical.Action := ⟨0, 0⟩

private def outputOnlyBundle (actions : Nat) : Zcash.Pools.Orchard.Historical.Bundle :=
  ⟨false, true, 0, 0, List.replicate actions action, 0, false⟩

private def spendOnlyBundle (actions : Nat) : Zcash.Pools.Orchard.Historical.Bundle :=
  ⟨true, false, 0, 0, List.replicate actions action, 0, false⟩

private def budgetProjection (orchard ironwood : Nat) : Transaction :=
  { emptyProjection with
    orchard := if orchard = 0 then none else some (outputOnlyBundle orchard)
    ironwood := if ironwood = 0 then none else some (spendOnlyBundle ironwood) }

private def sharedBudgetAccepted : Bool :=
  checkNu7ShieldedBudget [budgetProjection 200 0, budgetProjection 0 131]

private def resetsAtNu7 : Bool := historyResets accountingConsensus 12

/-- The byte-identical historical prefix has already spent its Sprout value.
Supply a nonzero inherited balance to the real completion path so a reset
that destroys it is observable without inventing replacement ancestry. -/
private def inheritedSproutAfter : Except RejectReason (Int × Int) := do
  let coinbase := { emptyProjection with
    inputs := [⟨⟨0, 0xffffffff⟩, 0xffffffff, ByteArray.empty⟩]
    consensusBranchId := some (branchId .nu7)
    authDigest := some 0 }
  let block : Zcash.Primitives.Historical.Block := ⟨0, 0, 0, 4, 0, 0x0300ffff, 0, 0, 0, [coinbase]⟩
  let initial := genesisState ⟨"supplied-sprout-parent", "", accountingConsensus, true⟩ block 1
  let branch := branchId .nu7
  let entry : ByteArray := ⟨(List.replicate (Zcash.Commitments.Historical.entryBytes branch) 0).toArray⟩
  let before := { initial with
    height := 11
    history := some ⟨branchId .nu6_3, 1, 1, 0, #[⟨0, entry⟩]⟩
    sprout := { initial.sprout with valueBalance := 202 } }
  let prepared : Prepared := {
    before, block, era := .nu7, candidateUtxos := before.utxos,
    candidateSproutNullifiers := before.sprout.nullifiers, candidateSaplingNullifiers := before.sapling.nullifiers,
    scriptContexts := [], feeTotal := 0, deferredNetChange := 0, sproutDelta := 0, saplingDelta := 0,
    transparentDelta := 0, sproutCommitments := 0, saplingCommitments := 0, jobs := [] }
  let completion : Completion := {
    sigops := 0, sprout := before.sprout.current, sapling := before.sapling.current, trace := [],
    orchard := before.orchard.current, ironwood := before.ironwood.current, recovered := [],
    blockCommitment := some block.commitment,
    history := some ⟨branch, 1, 1, 0, #[⟨0, entry⟩]⟩ }
  let after ← acceptPrepared prepared completion
  pure (after.sprout.valueBalance, Zcash.Chain.Historical.trackedLedgerValue after)

private def inheritedSproutObservation : Json :=
  let scope := [("scope", toJson "source-component"), ("stage", toJson "installed-pools")]
  match inheritedSproutAfter with
  | .error _ => Json.mkObj (scope ++ [("outcome", toJson "rejected")])
  | .ok (sprout, issued) => Json.mkObj (scope ++ [
      ("outcome", toJson "accepted"), ("sprout", toJson sprout), ("issued", toJson issued)])

private def observation (stage : String) (outcome : String) (key : String) (value : Bool) : Json :=
  Json.mkObj [
    ("scope", toJson "source-component"),
    ("stage", toJson stage),
    ("outcome", toJson outcome),
    (key, toJson value)]

private def report : Json :=
  Json.mkObj [
    ("schemaVersion", toJson (1 : Nat)),
    ("cases", Json.mkObj [
      ("nu7-current-fee-reissuance",
        observation "nsm-parent-reserve" "accepted" "additionalIndependentOfCurrentFees"
          additionalIndependentOfCurrentFees),
      ("nu7-gross-fee-coinbase",
        observation "nu7-coinbase-entitlement"
          (if minerFeeEntitled then "accepted" else "rejected") "minerFeeEntitled" minerFeeEntitled),
      ("nu7-seed-double-credit",
        observation "nsm-seed-interpretation" "accepted" "seedInstalledExactlyOnce" seedInstalledExactlyOnce),
      ("nu7-header-window-selection",
        observation "header-difficulty" "accepted" "usesNu7Window" usesNu7Window),
      ("nu7-shared-shielded-budget",
        observation "shielded-budget" (if sharedBudgetAccepted then "accepted" else "rejected")
          "accepted" sharedBudgetAccepted),
      ("nu7-history-reset-selection",
        observation "history-reset" "accepted" "resetsAtNu7" resetsAtNu7),
      ("nu7-inherited-sprout", inheritedSproutObservation)
    ])]

def run (args : List String) : IO UInt32 := do
  match args with
  | [] => IO.println report.compress; return 0
  | _ => IO.eprintln "historical_nu7_mutation_probe"; return 2

end Tests.HistoricalNu7MutationDriver

public def main (args : List String) : IO UInt32 := Tests.HistoricalNu7MutationDriver.run args
