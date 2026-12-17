module
import all Tests.HistoricalFundingPhaseFixtures
import all Zcash.Network.Historical

import Tests.HistoricalFundingQueryPhase
import Tests.HistoricalFundingLateBlossom
import Zcash.Accounting.Historical.Proofs
import Zcash.Upgrades.Historical
meta import Tests.HistoricalFundingQueryPhase
meta import Tests.HistoricalFundingLateBlossom
meta import Zcash.Accounting.Historical.Proofs
meta import Zcash.Upgrades.Historical

namespace Tests.HistoricalFundingPhase

open Zcash.Network.Historical Zcash.Validation.Historical
open Tests.HistoricalFundingPhaseFixtures

-- Actual deployment/rate/range/coverage checks, not a synthetic native verdict.
#guard validDeployment lateBlossomProfile
example : FundingScheduleCoherent lateBlossomProfile.consensus := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro blossom _
    change 0 ≤ blossom
    exact Nat.zero_le _
  · intro parameters impossible
    change (none : Option Nu7Parameters) = some parameters at impossible
    contradiction

example : fundingRecipientAt lateBlossomProfile.consensus rotatingStream 149 = some firstRecipient ∧
    fundingRecipientAt lateBlossomProfile.consensus rotatingStream 150 = some secondRecipient := by
  decide
#guard
  let consensus := lateBlossomProfile.consensus
  let rules := Zcash.Upgrades.Historical.rewardsAt consensus 150
  ((activeFundingObligations rules consensus 150 100).find? (·.streamId == 0)).map
    (·.recipient) == some secondRecipient

example : fundingFirstHalvingHeight (blossomAt (some 6)) = 282 ∧
    fundingAddressPeriod (blossomAt (some 6)) 5 = 1 ∧
    fundingAddressPeriod (blossomAt (some 6)) 6 = 2 := by decide

example : fundingFirstHalvingHeight (blossomAt none) = 144 ∧
    fundingFirstHalvingHeight (blossomAt (some 143)) = 145 ∧
    fundingFirstHalvingHeight (blossomAt (some 144)) = 144 ∧
    fundingFirstHalvingHeight lateBlossomProfile.consensus = 144 := by decide

private def inconsistentInterval : Consensus :=
  let base := blossomAt (some 6)
  { base with subsidy := { base.subsidy with postBlossomHalvingInterval := 289 } }

example : ¬ FundingScheduleCoherent inconsistentInterval := by
  intro coherent
  have impossible : (289 : Nat) = 2 * 144 := coherent.postBlossomDouble
  omega

-- These are the public schedule's input constants, not a funded-stream
-- observation at H650000 (which is before its funding range).
private def mainnetPhase : Consensus :=
  let base := blossomAt (some 653_600)
  { base with subsidy := {
      base.subsidy with
        slowStartInterval := 20_000
        preBlossomHalvingInterval := 840_000
        postBlossomHalvingInterval := 1_680_000
        fundingPeriodLength := 35_000 } }

example : fundingFirstHalvingHeight mainnetPhase = 1_046_400 ∧
    fundingAddressPeriod mainnetPhase 650_000 = 36 ∧
    fundingAddressPeriod mainnetPhase 700_000 = 38 := by decide

example : fundingFirstHalvingHeight (nu7At 279 true) = 288 ∧
    fundingFirstHalvingHeight (nu7At 282 true) = 282 ∧
    fundingFirstHalvingHeight (nu7At 285 true) = 282 ∧
    fundingFirstHalvingHeight (nu7At 279 false) = 282 := by decide

-- At H279 half the period remains; those three blocks become nine.
example : fundingAddressPeriod (nu7At 279 true) 278 = 46 ∧
    fundingAddressPeriod (nu7At 279 true) 279 = 46 ∧
    fundingAddressPeriod (nu7At 279 true) 287 = 46 ∧
    fundingAddressPeriod (nu7At 279 true) 288 = 47 ∧
    fundingAddressPeriod (nu7At 279 true) 306 = 48 := by decide

end Tests.HistoricalFundingPhase
