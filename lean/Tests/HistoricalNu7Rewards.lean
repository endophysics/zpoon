module

import Zcash.Accounting.Historical.Exec
import Zcash.Accounting.Historical.Spec
meta import Zcash.Accounting.Historical.Exec
meta import Zcash.Accounting.Historical.Spec

namespace Tests.HistoricalNu7Rewards

open Zcash.Network.Historical Zcash.Validation.Historical Zcash.Accounting.Historical

private def recipientHash : Array UInt8 := Array.replicate 20 0x2a

private def canonicalRecipientScript : ByteArray :=
  ⟨#[0x76, 0xa9, 0x14] ++ recipientHash ++ #[0x88, 0xac]⟩

private def equivalentNoncanonicalScript : ByteArray :=
  ⟨#[0x76, 0xa9, 0x4c, 0x14] ++ recipientHash ++ #[0x88, 0xac]⟩

private def recipient : FundingAddress :=
  ⟨.transparent, "tcanonical", canonicalRecipientScript⟩

private def stream : FundingStream :=
  ⟨7, 480, 505, 100, 100, #[.direct recipient, .direct recipient]⟩

private def consensus : Consensus :=
  ⟨⟨0, 0, "", 0, ByteArray.empty, 0, ByteArray.empty⟩,
    ⟨some 2, some 4, some 6, some 8, some 106, some 108,
      some 280, some 296, some 412, some 420, some 480, none⟩,
    ⟨200, 9, 0, 17, 16, 32, 150, 75, false, some 299187⟩,
    ⟨2_100_000_000_000_000, 1_250_000_000, 0, 144, 288, 100, false,
      #[], 6, #[stream], #[]⟩,
    ⟨0, none, 0, false, none⟩, some 408, some ⟨1_000, 480⟩, none⟩

private def rules : RewardRules :=
  ⟨emissionAt true (some 6) (some 480), true, true⟩

private def totalAtActivation : Int := sourceTotalBlockSubsidy consensus 480 0

#guard validNu7Parameters consensus
#guard sourceBlockSubsidy consensus 479 == 312_500_000
#guard sourceBlockSubsidy consensus 480 == 104_166_666
#guard sourceBlockSubsidy consensus 749 == 104_166_666
#guard sourceBlockSubsidy consensus 750 == 52_083_333
#guard blockSubsidy rules.emission consensus.subsidy 480 == sourceBlockSubsidy consensus 480
#guard totalAtActivation == 104_166_667

-- At activation, the reserve contribution is computed from gross aggregate
-- fees, while the miner receives exactly the remainder.
#guard (checkedCoinbaseClaimAndDelta rules consensus 480 (totalAtActivation + 4) 10 0).map
  CheckedReward.claim == some true
#guard (checkedCoinbaseClaimAndDelta rules consensus 480 (totalAtActivation + 10) 10 0).map
  CheckedReward.claim == some false
#guard (checkedCoinbaseClaimAndDelta rules consensus 480 (totalAtActivation - 2) 10 0).map
  CheckedReward.claim == some false

private def activationPayment : FundingPayment :=
  ⟨stream.id, recipient, totalAtActivation⟩

-- The funding obligation is based on total subsidy, including the one-zatoshi
-- activation reissuance, and the direct script is an exact canonical byte match.
example : sourceFundingObligation consensus 480 totalAtActivation stream = some
    ⟨stream.id, .direct recipient, totalAtActivation⟩ := by
  rfl

example : SourceTransparentFundingMatch ⟨totalAtActivation, canonicalRecipientScript⟩ activationPayment := by
  simp [SourceTransparentFundingMatch, activationPayment, recipient]

example : ¬ SourceTransparentFundingMatch ⟨totalAtActivation, equivalentNoncanonicalScript⟩ activationPayment := by
  unfold SourceTransparentFundingMatch
  decide

#guard (sourceFundingObligation consensus 504 (sourceTotalBlockSubsidy consensus 504 1) stream).isSome
#guard (sourceFundingObligation consensus 505 (sourceTotalBlockSubsidy consensus 505 1) stream).isNone

private def earlyNu7 : Consensus :=
  { consensus with
    activations := { consensus.activations with nu7 := some 120 }
    nu7 := some ⟨1_000, 120⟩ }

-- The signed quotient floors negative partial periods: truncation toward zero
-- would produce -52 instead of the required -53.
#guard sourceFundingAddressPeriod earlyNu7 1 == -53

end Tests.HistoricalNu7Rewards
