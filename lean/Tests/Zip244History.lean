import Zcash.Validation.Historical.V5SignatureDigestExec

namespace Tests.Zip244History

open Zcash.Network.Historical
open Zcash.Primitives.Blake2b256
open Zcash.Types
open Zcash.Upgrades.Historical
open Zcash.Validation.Historical
open Zcash.Validation.Historical.V5SignatureDigest

private def scriptA : ByteArray := ByteArray.mk #[0x51]
private def scriptB : ByteArray := ByteArray.mk #[0x52, 0x53]
private def fill (size : Nat) (byte : UInt8) : ByteArray := ⟨Array.replicate size byte⟩

/-- A deliberately small deployment used only to drive real historical context
controls. It has NU5 active at the fixture height; it is not a native-chain
or proof-verification fixture. -/
private def profile : Profile :=
  { profileId := "zip244-history-context"
    profileSha256 := ""
    zebraCompatible := true
    consensus :=
      { genesis :=
          { blockHash := 0, rawSha256 := 0, rawHex := "", emptySproutRoot := 0
            emptySproutFrontier := ByteArray.empty, emptySaplingRoot := 0
            emptySaplingFrontier := ByteArray.empty }
        activations :=
          { overwinter := none, sapling := none, blossom := none, heartwood := none, canopy := none
            nu5 := some 1 }
        pow :=
          { equihashN := 48, equihashK := 5, powLimit := 65535, averagingWindow := 17
            maxAdjustUp := 16, maxAdjustDown := 32, preBlossomSpacing := 150
            postBlossomSpacing := 75, noRetargeting := true, minDifficultyAfterParentHeight := none }
        subsidy :=
          { maxMoney := 2_100_000_000_000_000, maxSubsidy := 0, slowStartInterval := 0
            preBlossomHalvingInterval := 1, postBlossomHalvingInterval := 1, coinbaseMaturity := 0
            coinbaseMustBeShielded := false, founders := #[], fundingPeriodLength := 1
            fundingStreams := #[] }
        exceptions :=
          { localFutureSeconds := 0, mtpFutureFirstHeight := none, mtpFutureSeconds := 0
            zip209Enabled := false, sproutBalanceCheckpoint := none } } }

private def block : Zcash.Primitives.Historical.Block :=
  { rawSha256 := 0, hash := 1, parentHash := 0, version := 4, time := 0, nBits := 0
    merkleRoot := 0, commitment := 0, rawSize := 0, transactions := [] }

private def state : State :=
  { genesisState profile block 0 with height := 1, headers := #[] }

private def prepared : Prepared :=
  { block
    before := state
    era := .nu5
    candidateUtxos := state.utxos
    candidateSproutNullifiers := state.sprout.nullifiers
    candidateSaplingNullifiers := state.sapling.nullifiers
    scriptContexts := []
    feeTotal := 0
    deferredNetChange := 0
    sproutDelta := 0
    saplingDelta := 0
    transparentDelta := 0
    sproutCommitments := 0
    saplingCommitments := 0
    jobs := [] }

private def common : ByteArray :=
  ByteArray.mk #[5, 0, 0, 0x80, 0x0a, 0x27, 0xa7, 0x26, 0xb4, 0xd0, 0xd6, 0xc2,
    0, 0, 0, 0, 0, 0, 0, 0]

private def emptyV5 : ByteArray := common ++ ByteArray.mk #[0, 0, 0, 0, 0]
private def wrongBranchV5 : ByteArray :=
  emptyV5.set! 8 0x19 |>.set! 9 0x1b |>.set! 10 0xa8 |>.set! 11 0x5b

private def decodedBranch : ByteArray → Option Zcash.Transaction.V5.View
  | bytes => (Zcash.Transaction.V5.decodeExact ⟨bytes, 0, bytes.size⟩).toOption

/-- Both branch controls use the decoded V5 branch and the actual policy
selected by the prepared state's parent. -/
private def nu62Profile : Profile :=
  { profile with consensus := { profile.consensus with activations :=
    { profile.consensus.activations with nu6 := some 1, nu6_1 := some 1, nu6_2 := some 1 } } }

private def nu62State : State := { state with profile := nu62Profile }
private def nu62Prepared : Prepared := { prepared with before := nu62State, era := .nu6_2 }

private def withBranch (branch : Nat) : ByteArray :=
  emptyV5.set! 8 (UInt8.ofNat branch) |>.set! 9 (UInt8.ofNat (branch / 256)) |>.set! 10
    (UInt8.ofNat (branch / 65536)) |>.set! 11 (UInt8.ofNat (branch / 16777216))

private def nu62V5 : ByteArray := withBranch (branchId .nu6_2)

private def branchControls : Bool :=
  match decodedBranch emptyV5, decodedBranch wrongBranchV5, decodedBranch nu62V5 with
  | some good, some bad, some later =>
      v5EraAllowed prepared && v5EraAllowed nu62Prepared &&
        (requireV5Branch good prepared).isOk && !(requireV5Branch bad prepared).isOk &&
        (requireV5Branch later nu62Prepared).isOk && !(requireV5Branch good nu62Prepared).isOk
  | _, _, _ => false

#guard branchControls

private def historicalOutput (value : Int) (scriptPubKey : ByteArray) : Output := { value, scriptPubKey }

private def transaction (hash : Hash32) (inputs : List TxInput) (outputs : List Output)
    (outputsBounded : outputs.length ≤ UInt32.size) : Transaction :=
  { hash
    version := 5
    overwintered := true
    versionGroupId := Zcash.Transaction.V5.nu5GroupId.toNat
    expiryHeight := 0
    rawSize := 0
    lockTime := 0
    inputs
    outputs
    outputsBounded
    joinSplits := []
    saplingBalance := 0
    saplingSpends := []
    saplingCommitments := []
    consensusBranchId := some (branchId .nu5)
    authDigest := some 0 }

private def input (hash : Hash32) (index : UInt32 := 0) : TxInput :=
  { point := { hash, index }, sequence := 0xffffffff, scriptSig := ByteArray.empty }

private def parentPoint : OutPoint := { hash := 10, index := 0 }
private def parentOutput : Output := historicalOutput 11 scriptA
private def createdOutput : Output := historicalOutput 29 scriptB
private def created : Transaction := transaction 20 [] [createdOutput] (by decide)
private def createdPoint : OutPoint := { hash := created.hash, index := 0 }
private def spender : Transaction := transaction 30 [input parentPoint.hash, input created.hash] [] (by decide)
private def wrongTransaction : Transaction := transaction 31 [input parentPoint.hash, input 21] [] (by decide)
private def duplicateSpend : Transaction :=
  transaction 32 [input parentPoint.hash, input created.hash, input created.hash] [] (by decide)

private def parentTable : UtxoTable :=
  (∅ : UtxoTable).insert parentPoint
    { point := parentPoint, output := parentOutput, originHeight := 0, coinbase := false, originVersion := 5 }

private def afterCreated : UtxoTable :=
  (addOutputs created 2 false 0 parentTable 0 created.outputs (by decide)).1

private def parentFold : Fold :=
  { utxos := parentTable
    sproutNullifiers := ∅
    saplingNullifiers := ∅
    contextsRev := [[]]
    fees := 0
    sproutValueDelta := 0
    saplingValueDelta := 0
    transparentValueDelta := 0 }

private def emptyFold : Fold := { parentFold with utxos := ∅ }

private def orderedResolution :=
  spendInputs profile.consensus 2 spender afterCreated spender.inputs

/-- The second input spends an output inserted by the preceding same-block
transaction. The executor returns previous outputs in input order, not table
order. -/
private def sameBlockOrder : Bool :=
  match orderedResolution with
  | .ok (_, [first, second], total, false) =>
      first.value == parentOutput.value && first.scriptPubKey == parentOutput.scriptPubKey &&
        second.value == createdOutput.value && second.scriptPubKey == createdOutput.scriptPubKey && total == 40
  | _ => false

#guard sameBlockOrder

/-- The wrong parent table, a different transaction's outpoint, and a repeated
same-block outpoint are three separate real lookup failures. -/
private def sourceLookupControls : Bool :=
  (match spendInputs profile.consensus 2 spender parentTable spender.inputs with
    | .error .missingUtxo => true | _ => false) &&
  (match spendInputs profile.consensus 2 wrongTransaction afterCreated wrongTransaction.inputs with
    | .error .missingUtxo => true | _ => false) &&
  (match spendInputs profile.consensus 2 duplicateSpend afterCreated duplicateSpend.inputs with
    | .error .missingUtxo => true | _ => false)

#guard sourceLookupControls


private def testHash : Interpretation := fun _ _ =>
  ⟨⟨Array.replicate 32 0⟩, by simp [ByteArray.size]⟩

/-- This structural block deliberately does not claim consensus admission.
The exact V5 projection reaches preparation; a wrong DTO or ordinal cannot. -/
private def rawSelectionControls : Bool :=
  let rawBlock := fill 140 0 ++ ByteArray.mk #[0, 1] ++ emptyV5
  match decodedBranch emptyV5 with
  | none => false
  | some view =>
    match Zcash.Validation.Historical.V5ComputedProjection.fromView testHash 0 view with
    | .error _ => false
    | .ok projected =>
      let supplied := { block with transactions := [projected] }
      let wrong := { supplied with transactions := [{ projected with lockTime := 1 }] }
      (match preparedContextAtRaw testHash rawBlock state wrong 0 0 with
        | .error .projectionMismatch => true | _ => false) &&
      (match preparedContextAtRaw testHash rawBlock state supplied 0 1 with
        | .error .missingTransaction => true | _ => false) &&
      (match preparedContextAtRaw testHash rawBlock state supplied 0 0 with
        | .error (.preparation _) => true | _ => false)

#guard rawSelectionControls


private def saplingOutput : ByteArray :=
  fill 32 0x44 ++ fill 32 0x45 ++ fill 32 0x46 ++ fill 580 0x47 ++ fill 80 0x48

private def outputOnlySapling : ByteArray :=
  common ++ ByteArray.mk #[0, 0, 0, 1] ++ saplingOutput ++ fill 8 0 ++ fill 192 0xc0 ++ fill 64 0xd0 ++
    ByteArray.mk #[0]

private def orchardAction : ByteArray := fill 820 0x50
private def orchardUse : ByteArray :=
  common ++ ByteArray.mk #[0, 0, 0, 0, 1] ++ orchardAction ++ ByteArray.mk #[0] ++ fill 8 0 ++
    fill 32 0x59 ++ ByteArray.mk #[1, 0xac] ++ fill 64 0xe0 ++ fill 64 0xf0

/-- The historical endpoint admits only a real authorization occurrence:
output-only Sapling binding and indexed Orchard action both use their actual
source structure, while the shared shielded context has no transparent inputs. -/
private def realShieldedUses : Bool :=
  let context : Zcash.Transaction.SignatureDigest.V5.Context := { target := .shielded, previousOutputs := [] }
  (match Zcash.Transaction.V5.decodeExact ⟨outputOnlySapling, 0, outputOnlySapling.size⟩ with
    | .ok view =>
        (match shieldedUseDigest testHash view prepared .saplingBinding [] with | .ok _ => true | _ => false) &&
          (match Zcash.Transaction.SignatureDigest.V5.digest testHash view context with | .ok _ => true | _ => false)
    | .error _ => false) &&
  (match Zcash.Transaction.V5.decodeExact ⟨orchardUse, 0, orchardUse.size⟩ with
    | .ok view => match shieldedUseDigest testHash view prepared (.orchardAction 0) [] with
      | .ok _ => true | _ => false
    | .error _ => false)

#guard realShieldedUses

end Tests.Zip244History
