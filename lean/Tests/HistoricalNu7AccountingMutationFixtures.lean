module

public import Zcash.Validation.Historical.Spec

@[expose] public section

namespace Tests.HistoricalNu7AccountingMutationFixtures

open Zcash.Network.Historical
open Zcash.Validation.Historical

/-! Concrete source-accounting values for independently compiled mutation
countermodels. They are arithmetic source components, not serialized blocks or
history witnesses. -/

def countermodelConsensus : Consensus := {
  genesis := {
    blockHash := 0
    rawSha256 := 0
    rawHex := ""
    emptySproutRoot := 0
    emptySproutFrontier := ByteArray.empty
    emptySaplingRoot := 0
    emptySaplingFrontier := ByteArray.empty }
  activations := {
    overwinter := some 1
    sapling := some 2
    blossom := some 3
    heartwood := some 4
    canopy := some 5
    nu5 := some 6
    nu6 := some 7
    nu6_1 := some 8
    nu6_2 := some 9
    nu6_3 := some 10
    nu7 := some 12 }
  pow := {
    equihashN := 200
    equihashK := 9
    powLimit := 1
    averagingWindow := 17
    maxAdjustUp := 16
    maxAdjustDown := 32
    preBlossomSpacing := 150
    postBlossomSpacing := 75
    noRetargeting := false
    minDifficultyAfterParentHeight := none }
  subsidy := {
    maxMoney := 20_000_000_000
    maxSubsidy := 1
    slowStartInterval := 0
    preBlossomHalvingInterval := 1_155_280_000
    postBlossomHalvingInterval := 2_310_560_000
    coinbaseMaturity := 100
    coinbaseMustBeShielded := false
    founders := #[⟨"accounting-witness", ⟨#[0x51]⟩⟩]
    fundingPeriodLength := 2_310_560_000 / 48
    fundingStreams := #[]
    lockboxDisbursements := #[] }
  exceptions := {
    localFutureSeconds := 0
    mtpFutureFirstHeight := none
    mtpFutureSeconds := 0
    zip209Enabled := false
    sproutBalanceCheckpoint := none }
  nu7 := some { initialNsmValueBalance := 0, nsmReissuanceHeight := 13 } }

def countermodelHeight : Nat := 13
def coefficientCountermodelConsensus : Consensus := {
  countermodelConsensus with
  subsidy := {
    countermodelConsensus.subsidy with
    preBlossomHalvingInterval := 840_000
    postBlossomHalvingInterval := 1_680_000
    fundingPeriodLength := 35_000 } }
def configuredCoefficientCountermodelConsensus : Consensus := {
  countermodelConsensus with
  subsidy := {
    countermodelConsensus.subsidy with
    preBlossomHalvingInterval := 144
    postBlossomHalvingInterval := 288
    fundingPeriodLength := 6 } }



example : validNu7Parameters countermodelConsensus = true := by decide

theorem source_nsm_legitimate :
    sourceNsmFeeContribution countermodelConsensus 11 0 = 0 := by
  decide

end Tests.HistoricalNu7AccountingMutationFixtures
