module
import all Zcash.Network.Historical

public import Tests.HistoricalGenesisFixtures

@[expose] public section

namespace Tests.HistoricalGenesisMutationControls

open Zcash.Types Zcash.Network.Historical Zcash.Primitives.Historical
open Zcash.Validation.Historical
open Tests.HistoricalGenesisFixtures

/- These controls retain the baseline negative predicates over the shared
concrete source-genesis fixtures. -/
theorem transparent_balance_is_rejected :
    ¬ SourceGenesisState controlProfile controlBlock transparentNonzero := by
  simp [SourceGenesisState, transparentNonzero, controlState, controlHeader, controlSprout,
    controlSapling, controlBlock, controlProfile, controlConsensus, controlWork, emptyOrchardState]

theorem sprout_balance_is_rejected :
    ¬ SourceGenesisState controlProfile controlBlock sproutNonzero := by
  simp [SourceGenesisState, sproutNonzero, controlState, controlHeader, controlSprout,
    controlSapling, controlBlock, controlProfile, controlConsensus, controlWork, emptyOrchardState]

theorem sapling_balance_is_rejected :
    ¬ SourceGenesisState controlProfile controlBlock saplingNonzero := by
  simp [SourceGenesisState, saplingNonzero, controlState, controlHeader, controlSprout,
    controlSapling, controlBlock, controlProfile, controlConsensus, controlWork, emptyOrchardState]

theorem sprout_anchor_is_rejected :
    ¬ SourceGenesisState controlProfile controlBlock sproutAnchorExtra := by
  simp [SourceGenesisState, sproutAnchorExtra, controlState, controlHeader, controlSprout,
    controlSapling, controlBlock, controlProfile, controlConsensus, controlWork, emptyOrchardState]
  intro _ _ _ equal
  have atExtra := congrArg (fun table : Std.TreeMap Hash32 TreeState => table[(1 : Hash32)]?) equal
  simp at atExtra

theorem sapling_anchor_is_rejected :
    ¬ SourceGenesisState controlProfile controlBlock saplingAnchorExtra := by
  simp [SourceGenesisState, saplingAnchorExtra, controlState, controlHeader, controlSprout,
    controlSapling, controlBlock, controlProfile, controlConsensus, controlWork, emptyOrchardState]
  intro _ _ _ equal
  have atExtra := congrArg (fun table : HashSet => table[(1 : Hash32)]?) equal
  simp at atExtra

theorem source_genesis_origin_positive : GenesisOrigin controlProfile controlBlock controlState :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, by
    simp [validDeployment, controlProfile, controlConsensus, validLockboxDisbursements,
      validOrchardRestriction, validFundingStreams, fundingRangeConditions, fundingRateConditions,
      fundingCoverageConditions] <;> decide, source_genesis_positive⟩
