module

public import Tests.HistoricalGenesisFixtures
public import Zcash.Chain.Historical.SeedSpec
meta import Tests.HistoricalGenesisFixtures
meta import Zcash.Chain.Historical.SeedSpec

@[expose] public section

namespace Tests.SeedMutationWitness

open Zcash.Types Zcash.Primitives.Historical Zcash.Validation.Historical Zcash.Chain.Historical.Seed
open Tests.HistoricalGenesisFixtures

/- Supplied records exercise the source arithmetic, not accepted histories. -/
def tx : Transaction := {
  hash := 0, version := 1, overwintered := false, versionGroupId := 0,
  expiryHeight := 0, rawSize := 0, lockTime := 0, inputs := [],
  outputs := [⟨11, ByteArray.mk #[0x6a]⟩], outputsBounded := by decide,
  joinSplits := [], saplingBalance := 0, saplingSpends := [], saplingCommitments := [] }
def block : Block := { controlBlock with transactions := [tx] }
def prepared : Prepared := {
  block := block, before := controlState, era := .canopy,
  candidateUtxos := controlState.utxos,
  candidateSproutNullifiers := controlState.sprout.nullifiers,
  candidateSaplingNullifiers := controlState.sapling.nullifiers,
  scriptContexts := [], feeTotal := 7, deferredNetChange := 3,
  sproutDelta := 0, saplingDelta := 0, transparentDelta := 0,
  sproutCommitments := 0, saplingCommitments := 0, jobs := [], totalSubsidy := 100 }
def entry : Entry := ⟨ByteArray.mk #[1], 0, controlState, block, prepared, [], controlState⟩
def zeroFee : Entry := { entry with prepared := { prepared with feeTotal := 0 } }
def zeroDeferred : Entry := { entry with prepared := { prepared with deferredNetChange := 0 } }
def neutral : Entry :=
  { entry with
    block := controlBlock
    prepared := { prepared with feeTotal := 0, deferredNetChange := 0 } }
/-- 10 fees, 6 removed, 4 miner fees. The full entitlement of 14 is
consumed by the unspendable 11 and deferred 3. No new underclaim. -/
def removal : Entry :=
  let consensus := { controlConsensus with
    activations := { controlConsensus.activations with nu7 := some 3 }
    nu7 := some ⟨10, 6⟩ }
  let parent := { controlState with height := 3, profile := { controlProfile with consensus }, nsmValueBalance := 10 }
  { entry with
    before := parent
    prepared := { prepared with before := parent, feeTotal := 10, totalSubsidy := 10 }
    after := { parent with height := 4, nsmValueBalance := 16 } }
def firstPrefix : Entry := { entry with after := { controlState with height := 1 } }
def otherPrefix : Entry :=
  { zeroFee with
    raw := ByteArray.mk #[2]
    after := { controlState with height := 1 } }

def cases : List (String × Bool) := [
  ("positive", neutral.loss == 100),
  ("claim", entry.claim == 11 && entry.loss == 93),
  ("fee", zeroFee.loss == 86 && entry.loss == zeroFee.loss + 7),
  ("deferred", zeroDeferred.loss == 96 && entry.loss == zeroDeferred.loss - 3),
  ("removal", removal.loss == 0),
  ("same-height-prefix", firstPrefix.after.height == otherPrefix.after.height &&
    firstPrefix.raw != otherPrefix.raw && losses [firstPrefix] == [93] &&
    losses [otherPrefix] == [86]),
  ("total-control", (losses [entry, zeroFee, entry]).sum == 272),
  ("occurrences", losses [entry, zeroFee, entry] == [93, 86, 93]) ]

def main : IO Unit := do
  for (name, value) in cases do
    IO.println s!"{name}:{value}"

end Tests.SeedMutationWitness

public def main : IO Unit := Tests.SeedMutationWitness.main
