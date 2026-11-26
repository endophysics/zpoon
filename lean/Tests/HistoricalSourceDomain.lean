import Zcash.Chain.Historical.Spec

namespace Tests.HistoricalSourceDomain

open Zcash.Types Zcash.Network.Historical Zcash.Upgrades.Historical
open Zcash.Validation.Historical

-- Only the configured NU6.2 schedule and post-funding monetary coordinates
-- matter here. The full H419 parent and original bytes are checked by replay.
private def configured : Consensus :=
  ⟨⟨0, 0, "", 0, ByteArray.empty, 0, ByteArray.empty⟩,
   ⟨some 2, some 4, some 6, some 8, some 106, some 108,
    some 280, some 296, some 412, some 420⟩,
   ⟨200, 9, 0, 17, 16, 32, 150, 75, false, some 299187⟩,
   ⟨2_100_000_000_000_000, 1_250_000_000, 0, 144, 288, 100, false, #[], 6, #[], #[]⟩,
   ⟨0, none, 0, false, none⟩, some 408⟩

private def coinbase (claimed : Nat) : Transaction :=
  ⟨1, 4, true, 0x892f2085, claimed, 65, 0,
   [⟨⟨Hash32.zero, 0xffffffff⟩, 0xffffffff, bip34Prefix claimed⟩],
   [⟨312_500_000, ⟨#[0x51]⟩⟩], by decide, [], 0, [], [], none, none, none⟩

-- The old selection and the V4/Orchard-independent clauses do not separate
-- these projections from the admitted domain. In particular, the script can
-- claim a supported height without changing the parent's successor.
private theorem transparentSentinelClauses (claimed : Nat) :
    SourceTransactionFormat .unsupportedNu6_3 (coinbase claimed) ∧
    SourceBranchAuthorization .unsupportedNu6_3 (coinbase claimed) ∧
    SourceTransactionContext configured 420 (coinbase claimed) ∧
    SourceBip34 claimed (coinbase claimed) := by
  refine ⟨⟨rfl, Or.inl ⟨rfl, rfl⟩⟩, ⟨rfl, rfl, rfl⟩, fun _ => True.intro, ?_⟩
  refine ⟨_, rfl, Nat.le_refl _, ?_⟩
  simp

example : sourceBlockSubsidy configured 420 = 312_500_000 ∧
    sourceDeferredNetChange configured 420 = 0 := ⟨rfl, rfl⟩

example : eraAt configured 420 = some .unsupportedNu6_3 ∧
    eraAt configured 421 = some .unsupportedNu6_3 := ⟨rfl, rfl⟩

/-- This checks the source domain only. Combined with the selected eras above,
weakening it would admit the sentinel even for the transparent V4 projections
with claims 420, 421, or the misleading 419. -/
theorem configuredCutoffExcluded : ¬ SourceSupportedNext configured 419 .unsupportedNu6_3 ∧
    ¬ SourceSupportedNext configured 420 .unsupportedNu6_3 := by
  dsimp only [SourceSupportedNext, configured]
  decide

example : eraAt configured 419 = some .nu6_2 ∧ SourceSupportedNext configured 418 .nu6_2 := by
  dsimp only [SourceSupportedNext, configured] <;> decide

example : SourceSupportedNext {configured with activations := {configured.activations with nu6_3 := none}}
    420 .nu6_2 := by
  dsimp only [SourceSupportedNext, configured] <;> decide

end Tests.HistoricalSourceDomain
