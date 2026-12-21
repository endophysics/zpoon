module

public import Zcash.Accounting.Historical.Spec

public section

namespace Tests.HistoricalFundingPhaseFixtures

open Zcash.Network.Historical Zcash.Validation.Historical

private def recipient (name : String) (opcode : UInt8) : FundingRecipient :=
  .direct ⟨.transparent, name, ⟨#[opcode]⟩⟩

def firstRecipient : FundingRecipient := recipient "first" 0x51
def secondRecipient : FundingRecipient := recipient "second" 0x52

def rotatingStream : FundingStream :=
  ⟨0, 147, 151, 7, 100, #[firstRecipient, secondRecipient]⟩

/-- The entire late-Blossom schedule, not a public-network fixture. Its three
pre-NU6 streams each cover the half-open interval [147,151). -/
def lateBlossomProfile : Profile :=
  ⟨"late-blossom", "0000000000000000000000000000000000000000000000000000000000000000",
    ⟨⟨0, 0, "", 0, ByteArray.empty, 0, ByteArray.empty⟩,
      ⟨some 2, some 4, some 145, some 146, some 147, none, none, none, none, none, none, none⟩,
      ⟨200, 9, 262144, 17, 16, 32, 150, 75, false, none⟩,
      ⟨2_100_000_000_000_000, 1_250_000_000, 0, 144, 288, 100, false,
        #[⟨"founder", ⟨#[0x51]⟩⟩], 6,
        #[rotatingStream,
          { rotatingStream with id := 1, numerator := 5 },
          { rotatingStream with id := 2, numerator := 8 }], #[]⟩,
      ⟨0, none, 0, false, none⟩, none, none, none⟩, false⟩

def blossomAt (height : Option Nat) : Consensus :=
  let base := lateBlossomProfile.consensus
  { base with activations := { base.activations with blossom := height } }

def nu7At (activation : Nat) (optIn : Bool) : Consensus :=
  let base := blossomAt (some 6)
  { base with
    activations := { base.activations with nu7 := some activation }
    nu7 := if optIn then some ⟨0, activation⟩ else none }

/-- Before H144 the pre-Blossom quotient is zero. -/
theorem late_first_halving_source : SourceFirstHalvingHeight lateBlossomProfile.consensus 144 := by
  refine ⟨by decide, ?_⟩
  intro height before
  have beforeBlossom : ¬145 ≤ height := by omega
  have below : height / 144 = 0 := Nat.div_eq_of_lt before
  simp [sourceHalving, sourceActiveAt, lateBlossomProfile, beforeBlossom, below]

/-- At H282 the adjusted numerator is exactly 288. At prior heights both
pieces of the quotient are below their denominators. -/
theorem early_first_halving_source : SourceFirstHalvingHeight (blossomAt (some 6)) 282 := by
  refine ⟨by decide, ?_⟩
  intro height before
  by_cases active : 6 ≤ height
  · have below : (12 + (height - 6)) / 288 = 0 := Nat.div_eq_of_lt (by omega)
    simp [sourceHalving, sourceActiveAt, blossomAt, lateBlossomProfile, active, below]
  · have below : height / 144 = 0 := Nat.div_eq_of_lt (by omega)
    simp [sourceHalving, sourceActiveAt, blossomAt, lateBlossomProfile, active, below]

end Tests.HistoricalFundingPhaseFixtures
