module

public import Zcash.Validation.Historical.Spec

@[expose] public section

namespace Tests.HistoricalGenesisFixtures

open Zcash.Types Zcash.Network.Historical Zcash.Primitives.Historical
open Zcash.Validation.Historical

/-! Concrete source-genesis states shared by the baseline negative controls and
source-controlled mutant witnesses. -/
def controlConsensus : Consensus :=
  ⟨⟨0, 0, "", 0, ByteArray.empty, 0, ByteArray.empty⟩,
   ⟨some 1, some 2, some 3, some 4, some 5, none, none, none, none, none, none, none⟩,
   ⟨200, 9, 1, 17, 0, 0, 1, 1, false, none⟩,
   ⟨1, 1, 0, 1, 1, 1, false, #[⟨"founder", ⟨#[1]⟩⟩], 1, #[], #[]⟩,
   ⟨0, none, 0, false, none⟩, none, none, none⟩

def controlProfile : Profile :=
  ⟨"source-genesis-control",
    "0000000000000000000000000000000000000000000000000000000000000000",
    controlConsensus, false⟩

def controlBlock : Block :=
  ⟨0, 0, 0, 1, 0, 0x03000001, 0, 0, 0, []⟩

def controlWork : Nat := 2 ^ 255

def controlSprout : TreeState :=
  ⟨0, ByteArray.empty, 0⟩

def controlSapling : TreeState :=
  ⟨0, ByteArray.empty, 0⟩

def controlHeader : HeaderRecord :=
  ⟨controlBlock.hash, controlBlock.time, controlBlock.nBits, controlWork⟩

def controlState : State :=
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

theorem controlWork_valid : workFor controlBlock.nBits = some controlWork := by
  dsimp [controlBlock, controlWork, workFor, Zcash.Header.Compact.workFor,
    Zcash.Header.Compact.decodeCompact, Zcash.Header.Compact.compactExponent,
    Zcash.Header.Compact.compactMantissa, Zcash.Header.Compact.compactNegative]
  decide

def transparentNonzero : State :=
  { controlState with transparentValueBalance := 1 }

def sproutNonzero : State :=
  { controlState with sprout := { controlState.sprout with valueBalance := 1 } }

def saplingNonzero : State :=
  { controlState with sapling := { controlState.sapling with valueBalance := 1 } }

def sproutAnchorExtra : State :=
  { controlState with sprout := { controlState.sprout with
      anchors := controlState.sprout.anchors.insert 1 controlSprout } }

def saplingAnchorExtra : State :=
  { controlState with sapling := { controlState.sapling with
      anchors := controlState.sapling.anchors.insert 1 1 } }

macro "prove_source_genesis" : tactic =>
  `(tactic|
    (dsimp only [Zcash.Validation.Historical.SourceGenesisState]
     refine ⟨Tests.HistoricalGenesisFixtures.controlWork,
       Tests.HistoricalGenesisFixtures.controlWork_valid, ?_⟩
     simp [Tests.HistoricalGenesisFixtures.controlState,
       Tests.HistoricalGenesisFixtures.controlHeader,
       Tests.HistoricalGenesisFixtures.controlSprout,
       Tests.HistoricalGenesisFixtures.controlSapling,
       Tests.HistoricalGenesisFixtures.controlBlock,
       Tests.HistoricalGenesisFixtures.controlProfile,
       Tests.HistoricalGenesisFixtures.controlConsensus,
       Tests.HistoricalGenesisFixtures.controlWork,
       Zcash.Validation.Historical.emptyOrchardState]))

theorem source_genesis_positive : SourceGenesisState controlProfile controlBlock controlState := by
  prove_source_genesis

end Tests.HistoricalGenesisFixtures
