import Zcash.Validation.Historical.Spec

namespace Tests.HistoricalGenesisMutationControls

open Zcash.Types Zcash.Network.Historical Zcash.Primitives.Historical
open Zcash.Validation.Historical

/- These controls use a concrete independent source genesis. Each omission
keeps the positive state satisfiable but makes its paired negative state
satisfy the source predicate, so a kill is a theorem mismatch rather than an
elaboration or tuple-projection artifact. -/
private def controlConsensus : Consensus :=
  ⟨⟨0, 0, "", 0, ByteArray.empty, 0, ByteArray.empty⟩,
   ⟨some 1, some 2, some 3, some 4, some 5, none, none, none, none, none, none⟩,
   ⟨200, 9, 1, 17, 0, 0, 1, 1, false, none⟩,
   ⟨1, 1, 0, 1, 1, 1, false, #[⟨"founder", ⟨#[1]⟩⟩], 1, #[], #[]⟩,
   ⟨0, none, 0, false, none⟩, none⟩

private def controlProfile : Profile :=
  ⟨"source-genesis-control",
    "0000000000000000000000000000000000000000000000000000000000000000",
    controlConsensus, false⟩

private def controlBlock : Block :=
  ⟨0, 0, 0, 1, 0, 0x03000001, 0, 0, 0, []⟩

private def controlWork : Nat := 2 ^ 255

private def controlSprout : TreeState :=
  ⟨0, ByteArray.empty, 0⟩

private def controlSapling : TreeState :=
  ⟨0, ByteArray.empty, 0⟩

private def controlHeader : HeaderRecord :=
  ⟨controlBlock.hash, controlBlock.time, controlBlock.nBits, controlWork⟩

private def controlState : State :=
  { profile := controlProfile
    height := 0
    tip := controlBlock.hash
    chainWork := controlWork
    headers := #[controlHeader]
    utxos := ∅
    sprout := {
      current := controlSprout
      anchors := (∅ : Std.TreeMap Hash32 TreeState).insert controlSprout.root controlSprout
      nullifiers := ∅
      valueBalance := 0 }
    sapling := {
      active := false
      current := controlSapling
      anchors := (∅ : HashSet).insert controlSapling.root controlSapling.root
      nullifiers := ∅
      valueBalance := 0 }
    orchard := emptyOrchardState
    ironwood := emptyOrchardState
    history := none
    transparentValueBalance := 0
    deferredValueBalance := 0
    «prefix» := (∅ : Std.TreeMap Nat PrefixEntry).insert 0
      { height := 0, blockHash := controlBlock.hash, rawSha256 := controlBlock.rawSha256 } }

private theorem controlWork_valid : workFor controlBlock.nBits = some controlWork := by
  dsimp [controlBlock, controlWork, workFor, Zcash.Header.Compact.workFor,
    Zcash.Header.Compact.decodeCompact, Zcash.Header.Compact.compactExponent,
    Zcash.Header.Compact.compactMantissa, Zcash.Header.Compact.compactNegative]
  decide

theorem source_genesis_positive : SourceGenesisState controlProfile controlBlock controlState := by
  dsimp only [SourceGenesisState]
  refine ⟨controlWork, controlWork_valid, ?_⟩
  simp [controlState, controlHeader, controlSprout, controlSapling, controlBlock, controlProfile,
    controlConsensus, controlWork, emptyOrchardState]

private def transparentNonzero : State :=
  { controlState with transparentValueBalance := 1 }

private def sproutNonzero : State :=
  { controlState with sprout := { controlState.sprout with valueBalance := 1 } }

private def saplingNonzero : State :=
  { controlState with sapling := { controlState.sapling with valueBalance := 1 } }

private def sproutAnchorExtra : State :=
  { controlState with sprout := { controlState.sprout with
      anchors := controlState.sprout.anchors.insert 1 controlSprout } }

private def saplingAnchorExtra : State :=
  { controlState with sapling := { controlState.sapling with
      anchors := controlState.sapling.anchors.insert 1 1 } }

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
