module

import Zcash.Validation.Historical.V5SignatureDigestExec
meta import Zcash.Validation.Historical.V5SignatureDigestExec

namespace Tests.Zip244History

open Zcash.Network.Historical
open Zcash.Primitives.Blake2b256
open Zcash.Types
open Zcash.Upgrades.Historical
open Zcash.Validation.Historical
open Zcash.Validation.Historical.V5SignatureDigest

private def scriptA : ByteArray := ByteArray.mk #[0x51]
private def scriptB : ByteArray := ByteArray.mk #[0x52, 0x53]
private def scriptC : ByteArray := ByteArray.mk #[0x54, 0x55, 0x56]
private def scriptSubstitution : ByteArray := ByteArray.mk #[0x6a]
private def fill (size : Nat) (byte : UInt8) : ByteArray := ⟨Array.replicate size byte⟩

/-- A finite deployment fixture. It supplies state and policy only; it is not
an ancestry, Script-execution, signature, or proof-validity claim. -/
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
          { overwinter := some 1, sapling := some 2, blossom := some 3, heartwood := some 4
            canopy := some 5, nu5 := some 6, nu6 := some 7 }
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
  { rawSha256 := 0, hash := 0, parentHash := 0, version := 4, time := 0, nBits := 0
    merkleRoot := 0, commitment := 0, rawSize := 0, transactions := [] }

private def state : State :=
  { genesisState profile block 0 with height := 5, headers := #[] }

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

private def score (bytes : ByteArray) : Nat :=
  bytes.data.foldl (fun total byte => (total * 17 + byte.toNat) % 251) 0

/-- This deliberately nonconstant oracle depends on both the parameter-block
domain and the complete message. It distinguishes the witness contexts; it is
not a claim to implement production BLAKE2b. -/
private def discriminatingHash : Interpretation := fun person message =>
  ⟨⟨Array.replicate 32 (UInt8.ofNat ((score person.1 + score message) % 256))⟩,
    by simp only [ByteArray.size, Array.size_replicate]⟩

private def legacyHash : LegacyHash := fun bytes =>
  ⟨⟨Array.replicate 32 (UInt8.ofNat (score bytes % 256))⟩,
    by simp only [ByteArray.size, Array.size_replicate]⟩

private def parentFirst : OutPoint := { hash := 90, index := 0 }
private def parentSecond : OutPoint := { hash := 91, index := 0 }
private def parentFirstOutput : Output := historicalOutput 40 scriptA
private def parentSecondOutput : Output := historicalOutput 50 scriptC
private def predecessorOutput : Output := historicalOutput 29 scriptB
private def selectedOutput : Output := historicalOutput 70 scriptA

private def fixtureUtxos : UtxoTable :=
  Std.TreeMap.insert
    ((∅ : UtxoTable).insert parentFirst
      { point := parentFirst, output := parentFirstOutput, originHeight := 0, coinbase := false, originVersion := 5 })
    parentSecond
    { point := parentSecond, output := parentSecondOutput, originHeight := 0, coinbase := false, originVersion := 5 }

private def fixtureState : State := { state with utxos := fixtureUtxos }

private def amountWire (value : UInt8) : ByteArray :=
  ByteArray.mk #[value, 0, 0, 0, 0, 0, 0, 0]

private def indexZero : ByteArray := ByteArray.mk #[0, 0, 0, 0]
private def finalSequence : ByteArray := ByteArray.mk #[0xff, 0xff, 0xff, 0xff]

private def wireInput (hash : Hash32) (script : ByteArray := ByteArray.empty) : ByteArray :=
  hash.toWireBytes ++ indexZero ++ (ByteArray.empty.push (UInt8.ofNat script.size)) ++ script ++ finalSequence

private def wireOutput (value : UInt8) (script : ByteArray) : ByteArray :=
  amountWire value ++ (ByteArray.empty.push (UInt8.ofNat script.size)) ++ script

private def coinbaseInput : ByteArray :=
  Hash32.zero.toWireBytes ++ ByteArray.mk #[0xff, 0xff, 0xff, 0xff] ++
    ByteArray.mk #[2, 0x56, 0] ++ finalSequence

private def saplingOutput : ByteArray :=
  fill 32 0x44 ++ fill 32 0x45 ++ fill 32 0x46 ++ fill 580 0x47 ++ fill 80 0x48

private def outputOnlySapling : ByteArray :=
  ByteArray.mk #[0, 1] ++ saplingOutput ++ fill 8 0 ++ fill 192 0xc0 ++ fill 64 0xd0

private def orchardAction : ByteArray := fill 820 0x50
private def orchardOutputUse : ByteArray :=
  ByteArray.mk #[1] ++ orchardAction ++ ByteArray.mk #[2] ++ fill 8 0 ++
    Zcash.Pools.Orchard.Historical.emptyRoot.toWireBytes ++ ByteArray.mk #[1, 0xac] ++
      fill 64 0xe0 ++ fill 64 0xf0

/-- The two indexed authorization fixtures retain unequal source signatures so
their source occurrence remains observable although ZIP 244 uses one common
shielded digest. -/
private def indexedSaplingSignature0 : ByteArray := fill 64 0x56
private def indexedSaplingSignature1 : ByteArray := fill 64 0x57
private def indexedOrchardSignature0 : ByteArray := fill 64 0x63
private def indexedOrchardSignature1 : ByteArray := fill 64 0x64

private def indexedSaplingUse : ByteArray :=
  ByteArray.mk #[2] ++ fill 96 0x50 ++ fill 96 0x51 ++ ByteArray.mk #[0] ++
    fill 8 0 ++ fill 32 0 ++ fill 192 0x53 ++ fill 192 0x54 ++
      indexedSaplingSignature0 ++ indexedSaplingSignature1 ++ fill 64 0x58

private def indexedOrchardUse : ByteArray :=
  ByteArray.mk #[2] ++ fill 820 0x60 ++ fill 820 0x61 ++ ByteArray.mk #[2] ++
    fill 8 0 ++ Zcash.Pools.Orchard.Historical.emptyRoot.toWireBytes ++ ByteArray.mk #[1, 0x62] ++
      indexedOrchardSignature0 ++ indexedOrchardSignature1 ++ fill 64 0x65

private def coinbaseCommon : ByteArray :=
  common.set! 16 6

private def coinbaseRaw : ByteArray :=
  coinbaseCommon ++ ByteArray.mk #[1] ++ coinbaseInput ++ ByteArray.mk #[1] ++ wireOutput 20 scriptA ++
    outputOnlySapling ++ ByteArray.mk #[0]

private def predecessorRaw : ByteArray :=
  common ++ ByteArray.mk #[1] ++ wireInput parentFirst.hash ++ ByteArray.mk #[1] ++
    wireOutput 29 scriptB ++ ByteArray.mk #[0, 0, 0]

private def predecessorHash : Hash32 :=
  match Zcash.Transaction.V5.decodeExact ⟨predecessorRaw, 0, predecessorRaw.size⟩ with
  | .ok view =>
      match Zcash.Validation.Historical.V5ComputedProjection.fromView discriminatingHash 1 view with
      | .ok transaction => transaction.hash
      | .error _ => 0
  | .error _ => 0

private def selectedRaw : ByteArray :=
  common ++ ByteArray.mk #[2] ++ wireInput parentSecond.hash ++ wireInput predecessorHash ++
    ByteArray.mk #[1] ++ wireOutput 70 scriptA ++ outputOnlySapling ++ orchardOutputUse

private def rawHeader : ByteArray :=
  ByteArray.mk #[4, 0, 0, 0] ++ fill 32 0 ++ fill 32 0 ++ fill 32 0 ++
    ByteArray.mk #[1, 0, 0, 0, 0xff, 0xff, 0, 3] ++ fill 32 0 ++ ByteArray.mk #[0]

private def sourceRaw : ByteArray :=
  rawHeader ++ ByteArray.mk #[3] ++ coinbaseRaw ++ predecessorRaw ++ selectedRaw

private def indexedSelectedRaw : ByteArray :=
  common ++ ByteArray.mk #[2] ++ wireInput parentSecond.hash ++ wireInput predecessorHash ++
    ByteArray.mk #[1] ++ wireOutput 70 scriptA ++ indexedSaplingUse ++ indexedOrchardUse

private def indexedSourceRaw : ByteArray :=
  rawHeader ++ ByteArray.mk #[3] ++ coinbaseRaw ++ predecessorRaw ++ indexedSelectedRaw

private def noAuthorizationSelectedRaw : ByteArray :=
  common ++ ByteArray.mk #[2] ++ wireInput parentSecond.hash ++ wireInput predecessorHash ++
    ByteArray.mk #[1] ++ wireOutput 70 scriptA ++ ByteArray.mk #[0, 0, 0]

private def noAuthorizationRaw : ByteArray :=
  rawHeader ++ ByteArray.mk #[3] ++ coinbaseRaw ++ predecessorRaw ++ noAuthorizationSelectedRaw

/-- The header projection is deliberately a finite fixture separate from the
V5 transaction projections. The public endpoint proves neither its raw digest
roles nor any parent ancestry. -/
private def headerProjection (rawSize : Nat) : Zcash.Primitives.Historical.Block :=
  { rawSha256 := 41, hash := 42, parentHash := 0, version := 4, time := 1, nBits := 0x0300ffff
    merkleRoot := 0, commitment := 0, rawSize, transactions := [] }

private def projectV5s (index : Nat) :
    List Zcash.Transaction.Supported.View → Option (List Transaction)
  | [] => some []
  | .v5 view :: rest =>
      match Zcash.Validation.Historical.V5ComputedProjection.fromView discriminatingHash index view,
          projectV5s (index + 1) rest with
      | .ok transaction, some transactions => some (transaction :: transactions)
      | _, _ => none
  | _ :: _ => none

private def blockFromRaw (raw : ByteArray) : Zcash.Primitives.Historical.Block :=
  match Zcash.Block.Supported.decodeExact ⟨raw, 0, raw.size⟩ with
  | .ok view =>
      match projectV5s 0 view.transactions with
      | some transactions => { headerProjection raw.size with transactions }
      | none => headerProjection raw.size
  | .error _ => headerProjection raw.size

private def sourceBlock : Zcash.Primitives.Historical.Block := blockFromRaw sourceRaw
private def indexedSourceBlock : Zcash.Primitives.Historical.Block := blockFromRaw indexedSourceRaw
private def noAuthorizationBlock : Zcash.Primitives.Historical.Block := blockFromRaw noAuthorizationRaw


private def requestAt (inputIndex : Nat) : TransparentRequest :=
  { inputIndex
    signature := ByteArray.mk #[0x30, 0x44]
    hashType := 1
    hashTypeByte := 1
    signatureWithHashType := ByteArray.mk #[0x30, 0x44, 1] }

private def selectedRequest : TransparentRequest := requestAt 1
private def predecessorRequest : TransparentRequest := requestAt 0

private def expectedSelectedInput : ByteArray :=
  predecessorHash.toWireBytes ++ indexZero ++ wireOutput 29 scriptB ++ finalSequence

private def expectedAmounts : ByteArray := amountWire 50 ++ amountWire 29
private def expectedScripts : ByteArray :=
  ByteArray.empty.push (UInt8.ofNat scriptC.size) ++ scriptC ++
    ByteArray.empty.push (UInt8.ofNat scriptB.size) ++ scriptB

private def alteredPredecessorBlock : Zcash.Primitives.Historical.Block :=
  match sourceBlock.transactions with
  | coinbase :: predecessor :: selected :: [] =>
      { sourceBlock with transactions := [coinbase,
        { predecessor with outputs := [historicalOutput 29 scriptSubstitution], outputsBounded := by decide },
        selected] }
  | _ => sourceBlock

private def wrongPredecessorIdBlock : Zcash.Primitives.Historical.Block :=
  match sourceBlock.transactions with
  | coinbase :: predecessor :: selected :: [] =>
      { sourceBlock with transactions := [coinbase, { predecessor with hash := predecessor.hash + 1 }, selected] }
  | _ => sourceBlock

private def reorderedPrefixBlock : Zcash.Primitives.Historical.Block :=
  match sourceBlock.transactions with
  | coinbase :: predecessor :: selected :: [] =>
      { sourceBlock with transactions := [predecessor, coinbase, selected] }
  | _ => sourceBlock

private def forwardRaw : ByteArray :=
  rawHeader ++ ByteArray.mk #[3] ++ coinbaseRaw ++ selectedRaw ++ predecessorRaw

private def forwardBlock : Zcash.Primitives.Historical.Block := blockFromRaw forwardRaw

/-- This retains the earlier raw-selection refusals under the prepared
endpoints' `(sha, hash)` signature. -/
private def rawSelectionControls : Bool :=
  match sourceBlock.transactions with
  | coinbase :: predecessor :: selected :: [] =>
      let wrong := { sourceBlock with transactions := [coinbase, predecessor, { selected with lockTime := 1 }] }
      (match preparedContextAtRaw legacyHash discriminatingHash sourceRaw fixtureState wrong 1 2 with
        | .error .projectionMismatch => true | _ => false) &&
      (match preparedContextAtRaw legacyHash discriminatingHash sourceRaw fixtureState sourceBlock 1 3 with
        | .error .missingTransaction => true | _ => false)
  | _ => false

#guard rawSelectionControls

/-- The closed public-path witness has a coinbase placeholder, a predecessor
spending one supplied parent output, and selected ordinal 2 spending a
different parent output at input 0 plus predecessor output 0 at input 1.
It checks concrete independent field messages and both computed DTO roles.
Script request faithfulness, Script validity, and parent ancestry remain
external to this finite supplied-state execution. -/
private def preparedPathControls : Bool :=
  match preparedContextAtRaw legacyHash discriminatingHash sourceRaw fixtureState sourceBlock 1 2 with
  | .ok (view, actualPrepared, resolved) =>
      match sourceBlock.transactions[2]?,
          preparedTransparentAtRaw legacyHash discriminatingHash sourceRaw fixtureState sourceBlock 1 2 selectedRequest,
          preparedTransparentAtRaw legacyHash discriminatingHash sourceRaw fixtureState sourceBlock 1 2 (requestAt 0),
          preparedTransparentAtRaw legacyHash discriminatingHash sourceRaw fixtureState sourceBlock 1 1 predecessorRequest,
          preparedShieldedUseAtRaw legacyHash discriminatingHash sourceRaw fixtureState sourceBlock 1 2 .saplingBinding,
          preparedShieldedUseAtRaw legacyHash discriminatingHash sourceRaw fixtureState sourceBlock 1 2 (.orchardAction 0),
          preparedShieldedUseAtRaw legacyHash discriminatingHash sourceRaw fixtureState sourceBlock 1 0 .saplingBinding with
      | some selected, .ok transparent, .ok transparentAtZero, .ok sibling,
          .ok sapling, .ok orchard, .ok _ =>
          sourceBlock.parentHash == 0 && sourceBlock.version == 4 && sourceBlock.time == 1 &&
            sourceBlock.nBits == 0x0300ffff && sourceBlock.rawSize == sourceRaw.size &&
            resolved == [parentSecondOutput, predecessorOutput] &&
            actualPrepared.scriptContexts == [[], [parentFirstOutput], [parentSecondOutput, predecessorOutput]] &&
            selected.hash ==
              Zcash.Validation.Historical.V5ComputedProjection.digestHash32
                (Zcash.Transaction.Identity.V5.digest discriminatingHash view).raw &&
            selected.authDigest == some
              (Zcash.Validation.Historical.V5ComputedProjection.digestHash32
                (Zcash.Transaction.AuthorizationCommitment.V5.digest discriminatingHash view).raw) &&
            Zcash.Transaction.SignatureDigest.V5.selectedInputMessage view
              (transparentContext selectedRequest resolved) 1 == some expectedSelectedInput &&
            Zcash.Transaction.SignatureDigest.V5.amountsMessage
              (transparentContext selectedRequest resolved).previousOutputs == expectedAmounts &&
            Zcash.Transaction.SignatureDigest.V5.scriptPubKeysMessage
              (transparentContext selectedRequest resolved).previousOutputs == expectedScripts &&
            transparent.raw != transparentAtZero.raw && transparent.raw != sibling.raw &&
              transparent.raw != sapling.raw && sapling.raw == orchard.raw &&
              (match rawDigest discriminatingHash view actualPrepared
                (transparentContext selectedRequest
                  [parentSecondOutput, historicalOutput 29 scriptSubstitution]) with
                | .ok altered => altered.raw != transparent.raw
                | .error _ => false)
      | _, _, _, _, _, _, _ => false
  | .error _ => false

#guard preparedPathControls

private def commonShieldedMatches (view : Zcash.Transaction.V5.View) (actualPrepared : Prepared)
    (resolved : List Output) (signature : Zcash.Transaction.SignatureDigest.V5.Signature) : Bool :=
  match rawDigest discriminatingHash view actualPrepared (shieldedContext resolved) with
  | .ok expected => expected.raw == signature.raw
  | .error _ => false

/-- The output-only ordinary bundle is a real Sapling binding occurrence and
retains the same resolved transparent context as the other ordinary uses. -/
private def preparedSaplingBindingUse : Bool :=
  match preparedContextAtRaw legacyHash discriminatingHash sourceRaw fixtureState sourceBlock 1 2 with
  | .ok (view, actualPrepared, resolved) =>
      match view.sapling.bindingSig,
          preparedShieldedUseAtRaw legacyHash discriminatingHash sourceRaw fixtureState sourceBlock 1 2
            .saplingBinding,
          preparedShieldedAuthorizationAtRaw legacyHash discriminatingHash sourceRaw fixtureState sourceBlock 1 2
            .saplingBinding with
      | some expected, .ok signature, .ok selected =>
          resolved == [parentSecondOutput, predecessorOutput] && view.sapling.spends == [] &&
            view.sapling.outputs != [] && selected == expected &&
              selected.extract sourceRaw == fill 64 0xd0 &&
                commonShieldedMatches view actualPrepared resolved signature
      | _, _, _ => false
  | .error _ => false

#guard preparedSaplingBindingUse

/-- Coinbase keeps its separate empty-context Sapling binding path. -/
private def preparedCoinbaseSaplingBindingUse : Bool :=
  match preparedContextAtRaw legacyHash discriminatingHash sourceRaw fixtureState sourceBlock 1 0 with
  | .ok (view, actualPrepared, resolved) =>
      match view.sapling.bindingSig,
          preparedShieldedUseAtRaw legacyHash discriminatingHash sourceRaw fixtureState sourceBlock 1 0
            .saplingBinding,
          preparedShieldedAuthorizationAtRaw legacyHash discriminatingHash sourceRaw fixtureState sourceBlock 1 0
            .saplingBinding with
      | some expected, .ok signature, .ok selected =>
          Zcash.Transaction.SignatureDigest.V5.isCoinbase view && resolved == [] &&
            view.sapling.spends == [] && view.sapling.outputs != [] && selected == expected &&
              selected.extract sourceRaw == fill 64 0xd0 &&
                commonShieldedMatches view actualPrepared resolved signature
      | _, _, _ => false
  | .error _ => false

#guard preparedCoinbaseSaplingBindingUse

/-- Index one chooses its own original Sapling authorization span while the
digest remains the common shielded digest. -/
private def preparedSaplingSpendUse : Bool :=
  match preparedContextAtRaw legacyHash discriminatingHash indexedSourceRaw fixtureState indexedSourceBlock 1 2 with
  | .ok (view, actualPrepared, resolved) =>
      match view.sapling.spends[1]?, view.sapling.spendAuthSigs[0]?, view.sapling.spendAuthSigs[1]?,
          preparedShieldedUseAtRaw legacyHash discriminatingHash indexedSourceRaw fixtureState indexedSourceBlock 1 2
            (.saplingSpend 1),
          preparedShieldedAuthorizationAtRaw legacyHash discriminatingHash indexedSourceRaw fixtureState
            indexedSourceBlock 1 2 (.saplingSpend 1) with
      | some _, some first, some second, .ok signature, .ok selected =>
          resolved == [parentSecondOutput, predecessorOutput] && selected == second &&
            first.extract indexedSourceRaw == indexedSaplingSignature0 &&
              second.extract indexedSourceRaw == indexedSaplingSignature1 &&
                selected.extract indexedSourceRaw == indexedSaplingSignature1 &&
                  first.extract indexedSourceRaw != selected.extract indexedSourceRaw &&
                    commonShieldedMatches view actualPrepared resolved signature
      | _, _, _, _, _ => false
  | .error _ => false

#guard preparedSaplingSpendUse

/-- Index one likewise chooses its own original Orchard authorization span,
independently from the common shielded digest. -/
private def preparedOrchardActionUse : Bool :=
  match preparedContextAtRaw legacyHash discriminatingHash indexedSourceRaw fixtureState indexedSourceBlock 1 2 with
  | .ok (view, actualPrepared, resolved) =>
      match view.orchard.actions[1]?, view.orchard.tail with
      | some _, some tail =>
          match tail.actionSigs[0]?, tail.actionSigs[1]?,
              preparedShieldedUseAtRaw legacyHash discriminatingHash indexedSourceRaw fixtureState
                indexedSourceBlock 1 2 (.orchardAction 1),
              preparedShieldedAuthorizationAtRaw legacyHash discriminatingHash indexedSourceRaw fixtureState
                indexedSourceBlock 1 2 (.orchardAction 1) with
          | some first, some second, .ok signature, .ok selected =>
              resolved == [parentSecondOutput, predecessorOutput] && selected == second &&
                first.extract indexedSourceRaw == indexedOrchardSignature0 &&
                  second.extract indexedSourceRaw == indexedOrchardSignature1 &&
                    selected.extract indexedSourceRaw == indexedOrchardSignature1 &&
                      first.extract indexedSourceRaw != selected.extract indexedSourceRaw &&
                        commonShieldedMatches view actualPrepared resolved signature
          | _, _, _, _ => false
      | _, _ => false
  | .error _ => false

#guard preparedOrchardActionUse

private def preparedOrchardBindingUse : Bool :=
  match preparedContextAtRaw legacyHash discriminatingHash indexedSourceRaw fixtureState indexedSourceBlock 1 2 with
  | .ok (view, actualPrepared, resolved) =>
      match view.orchard.tail,
          preparedShieldedUseAtRaw legacyHash discriminatingHash indexedSourceRaw fixtureState indexedSourceBlock 1 2
            .orchardBinding,
          preparedShieldedAuthorizationAtRaw legacyHash discriminatingHash indexedSourceRaw fixtureState
            indexedSourceBlock 1 2 .orchardBinding with
      | some tail, .ok signature, .ok selected =>
          resolved == [parentSecondOutput, predecessorOutput] && selected == tail.bindingSig &&
            selected.extract indexedSourceRaw == fill 64 0x65 &&
              commonShieldedMatches view actualPrepared resolved signature
      | _, _, _ => false
  | .error _ => false

#guard preparedOrchardBindingUse

private def preparedSaplingSpendMissingAuthorization : Bool :=
  match preparedContextAtRaw legacyHash discriminatingHash indexedSourceRaw fixtureState indexedSourceBlock 1 2 with
  | .ok (_, _, resolved) =>
      resolved == [parentSecondOutput, predecessorOutput] &&
        (match preparedShieldedUseAtRaw legacyHash discriminatingHash indexedSourceRaw fixtureState
            indexedSourceBlock 1 2 (.saplingSpend 2) with
          | .error .missingAuthorization => true | _ => false) &&
          (match preparedShieldedAuthorizationAtRaw legacyHash discriminatingHash indexedSourceRaw fixtureState
            indexedSourceBlock 1 2 (.saplingSpend 2) with
            | .error .missingAuthorization => true | _ => false)
  | .error _ => false

#guard preparedSaplingSpendMissingAuthorization

private def preparedSaplingBindingMissingAuthorization : Bool :=
  match preparedContextAtRaw legacyHash discriminatingHash noAuthorizationRaw fixtureState noAuthorizationBlock 1 2 with
  | .ok (view, _, resolved) =>
      view.sapling.spends == [] && view.sapling.outputs == [] && view.sapling.bindingSig == none &&
        resolved == [parentSecondOutput, predecessorOutput] &&
          (match preparedShieldedUseAtRaw legacyHash discriminatingHash noAuthorizationRaw fixtureState
              noAuthorizationBlock 1 2 .saplingBinding with
            | .error .missingAuthorization => true | _ => false) &&
            (match preparedShieldedAuthorizationAtRaw legacyHash discriminatingHash noAuthorizationRaw fixtureState
              noAuthorizationBlock 1 2 .saplingBinding with
              | .error .missingAuthorization => true | _ => false)
  | .error _ => false

#guard preparedSaplingBindingMissingAuthorization

private def preparedOrchardActionMissingAuthorization : Bool :=
  match preparedContextAtRaw legacyHash discriminatingHash indexedSourceRaw fixtureState indexedSourceBlock 1 2 with
  | .ok (_, _, resolved) =>
      resolved == [parentSecondOutput, predecessorOutput] &&
        (match preparedShieldedUseAtRaw legacyHash discriminatingHash indexedSourceRaw fixtureState
            indexedSourceBlock 1 2 (.orchardAction 2) with
          | .error .missingAuthorization => true | _ => false) &&
          (match preparedShieldedAuthorizationAtRaw legacyHash discriminatingHash indexedSourceRaw fixtureState
            indexedSourceBlock 1 2 (.orchardAction 2) with
            | .error .missingAuthorization => true | _ => false)
  | .error _ => false

#guard preparedOrchardActionMissingAuthorization

private def preparedOrchardBindingMissingAuthorization : Bool :=
  match preparedContextAtRaw legacyHash discriminatingHash noAuthorizationRaw fixtureState noAuthorizationBlock 1 2 with
  | .ok (view, _, resolved) =>
      view.orchard.actions == [] && view.orchard.tail == none &&
        resolved == [parentSecondOutput, predecessorOutput] &&
          (match preparedShieldedUseAtRaw legacyHash discriminatingHash noAuthorizationRaw fixtureState
              noAuthorizationBlock 1 2 .orchardBinding with
            | .error .missingAuthorization => true | _ => false) &&
            (match preparedShieldedAuthorizationAtRaw legacyHash discriminatingHash noAuthorizationRaw fixtureState
              noAuthorizationBlock 1 2 .orchardBinding with
              | .error .missingAuthorization => true | _ => false)
  | .error _ => false

#guard preparedOrchardBindingMissingAuthorization

private def shieldedUseOutcome {α : Type} (result : Except Error α) : String :=
  match result with
  | .ok _ => "accepted"
  | .error .missingAuthorization => "missing-authorization"
  | .error _ => "other-error"

private structure PreparedUseGuardResult where
  id : String
  expected : String
  outcome : String
  passed : Bool

private def preparedContextOutcome {α : Type} (result : Except Error α) : String :=
  match result with
  | .ok _ => "accepted"
  | .error (.predecessor (.mismatch 0)) => "predecessor-mismatch-0"
  | .error (.predecessor (.mismatch 1)) => "predecessor-mismatch-1"
  | .error (.preparation (.rejected .prepare .missingUtxo)) => "preparation-missing-utxo"
  | .error _ => "other-error"

/-- Each prefix row evaluates one narrow endpoint outcome. The report is the
only receipt consumed by the prepared-control host. -/
private def alteredPredecessorOutputOutcome : String :=
  match sourceBlock.transactions[1]?, alteredPredecessorBlock.transactions[1]? with
  | some predecessor, some altered =>
      if predecessor.outputs == [predecessorOutput] && altered.hash == predecessor.hash &&
          altered.outputs == [historicalOutput 29 scriptSubstitution] then
        preparedContextOutcome (preparedContextAtRaw legacyHash discriminatingHash sourceRaw fixtureState
          alteredPredecessorBlock 1 2)
      else "fixture-mismatch"
  | _, _ => "fixture-mismatch"

private def wrongPredecessorIdentityOutcome : String :=
  match sourceBlock.transactions[1]?, wrongPredecessorIdBlock.transactions[1]? with
  | some predecessor, some altered =>
      if altered.hash == predecessor.hash + 1 && altered.outputs == predecessor.outputs then
        preparedContextOutcome (preparedContextAtRaw legacyHash discriminatingHash sourceRaw fixtureState
          wrongPredecessorIdBlock 1 2)
      else "fixture-mismatch"
  | _, _ => "fixture-mismatch"

private def reorderedPrefixOutcome : String :=
  match sourceBlock.transactions, reorderedPrefixBlock.transactions with
  | coinbase :: predecessor :: selected :: [], first :: second :: reorderedSelected :: [] =>
      if first.hash == predecessor.hash && second.hash == coinbase.hash && reorderedSelected.hash == selected.hash then
        preparedContextOutcome (preparedContextAtRaw legacyHash discriminatingHash sourceRaw fixtureState
          reorderedPrefixBlock 1 2)
      else "fixture-mismatch"
  | _, _ => "fixture-mismatch"

/-- The selected V5 transaction occurs before its original predecessor, so
preparation—not predecessor projection—must reach the real missing UTXO. -/
private def forwardReferenceOutcome : String :=
  preparedContextOutcome (preparedContextAtRaw legacyHash discriminatingHash forwardRaw fixtureState forwardBlock 1 1)

private def mixedLegacyPrefix : ByteArray :=
  ByteArray.mk #[4, 0, 0, 0x80, 0x85, 0x20, 0x2f, 0x89, 1] ++
    wireInput parentFirst.hash ++ ByteArray.mk #[1] ++ wireOutput 29 scriptB ++
      fill 16 0 ++ ByteArray.mk #[0, 0, 0]

private def mixedLegacyRaw : ByteArray :=
  rawHeader ++ ByteArray.mk #[3] ++ coinbaseRaw ++ mixedLegacyPrefix ++ selectedRaw

private def mixedLegacyExpected : Transaction := { created with
  hash := (legacyHash (legacyHash mixedLegacyPrefix).val).toHash32
  version := 4
  versionGroupId := 0x892f2085
  rawSize := mixedLegacyPrefix.size
  inputs := [input parentFirst.hash]
  consensusBranchId := none
  authDigest := none }

private def mixedLegacyPrefixOutcome (expected : Transaction) : String :=
  match Zcash.Block.Supported.decodeExact ⟨mixedLegacyRaw, 0, mixedLegacyRaw.size⟩ with
  | .error _ => "decode-error"
  | .ok blockView =>
    match blockView.transactions with
    | _ :: (.v4 view) :: _ =>
      match checkPredecessors legacyHash discriminatingHash 1 1 [.v4 view] [expected] with
      | .ok _ => "accepted"
      | .error (.mismatch 0) => "predecessor-mismatch-0"
      | .error (.mismatch 1) => "predecessor-mismatch-1"
      | .error _ => "other-error"
    | _ => "fixture-mismatch"

private def mixedLegacyDoubleShaOutcome : String :=
  mixedLegacyPrefixOutcome mixedLegacyExpected

private def mixedLegacyWrongDomainOutcome : String :=
  mixedLegacyPrefixOutcome { mixedLegacyExpected with hash := (legacyHash mixedLegacyPrefix).toHash32 }

private def checkedPredecessorOutput : Bool :=
  alteredPredecessorOutputOutcome == "predecessor-mismatch-1"

private def checkedPredecessorIdentity : Bool :=
  wrongPredecessorIdentityOutcome == "predecessor-mismatch-1"

private def checkedPredecessorOrder : Bool :=
  reorderedPrefixOutcome == "predecessor-mismatch-0"

private def checkedLegacyPrefixIdentity : Bool :=
  mixedLegacyDoubleShaOutcome == "accepted"

private def refusedLegacyPrefixWrongDomain : Bool :=
  mixedLegacyWrongDomainOutcome == "predecessor-mismatch-1"

#guard checkedPredecessorOutput
#guard checkedPredecessorIdentity
#guard checkedPredecessorOrder
#guard checkedLegacyPrefixIdentity
#guard refusedLegacyPrefixWrongDomain

private def checkedContextResult (id expected outcome : String) : PreparedUseGuardResult :=
  { id, expected, outcome, passed := outcome == expected }

private def preparedSaplingSpendOutcome : String :=
  shieldedUseOutcome (preparedShieldedUseAtRaw legacyHash discriminatingHash indexedSourceRaw fixtureState
    indexedSourceBlock 1 2 (.saplingSpend 1))

private def preparedSaplingBindingOutcome : String :=
  shieldedUseOutcome (preparedShieldedUseAtRaw legacyHash discriminatingHash sourceRaw fixtureState sourceBlock 1 2
    .saplingBinding)

private def preparedOrchardActionOutcome : String :=
  shieldedUseOutcome (preparedShieldedUseAtRaw legacyHash discriminatingHash indexedSourceRaw fixtureState
    indexedSourceBlock 1 2 (.orchardAction 1))

private def preparedOrchardBindingOutcome : String :=
  shieldedUseOutcome (preparedShieldedUseAtRaw legacyHash discriminatingHash indexedSourceRaw fixtureState
    indexedSourceBlock 1 2 .orchardBinding)

private def preparedCoinbaseSaplingBindingOutcome : String :=
  shieldedUseOutcome (preparedShieldedUseAtRaw legacyHash discriminatingHash sourceRaw fixtureState sourceBlock 1 0
    .saplingBinding)

private def preparedSaplingSpendMissingAuthorizationOutcome : String :=
  shieldedUseOutcome (preparedShieldedUseAtRaw legacyHash discriminatingHash indexedSourceRaw fixtureState
    indexedSourceBlock 1 2 (.saplingSpend 2))

private def preparedSaplingBindingMissingAuthorizationOutcome : String :=
  shieldedUseOutcome (preparedShieldedUseAtRaw legacyHash discriminatingHash noAuthorizationRaw fixtureState
    noAuthorizationBlock 1 2 .saplingBinding)

private def preparedOrchardActionMissingAuthorizationOutcome : String :=
  shieldedUseOutcome (preparedShieldedUseAtRaw legacyHash discriminatingHash indexedSourceRaw fixtureState
    indexedSourceBlock 1 2 (.orchardAction 2))

private def preparedOrchardBindingMissingAuthorizationOutcome : String :=
  shieldedUseOutcome (preparedShieldedUseAtRaw legacyHash discriminatingHash noAuthorizationRaw fixtureState
    noAuthorizationBlock 1 2 .orchardBinding)

private def preparedAggregateGuardResults : List PreparedUseGuardResult := [
  { id := "zip244-prepared-same-block-transparent-input-1", expected := "accepted",
    outcome := if preparedPathControls then "accepted" else "rejected", passed := preparedPathControls },
  { id := "zip244-prepared-ordinary-shielded-sapling-orchard", expected := "accepted",
    outcome := if preparedPathControls then "accepted" else "rejected", passed := preparedPathControls },
  { id := "zip244-prepared-coinbase-sapling-binding", expected := "accepted",
    outcome := preparedCoinbaseSaplingBindingOutcome, passed := preparedCoinbaseSaplingBindingUse }
]

private def preparedUseGuardResults : List PreparedUseGuardResult := [
  { id := "zip244-prepared-sapling-spend-index-1", expected := "accepted",
    outcome := preparedSaplingSpendOutcome, passed := preparedSaplingSpendUse },
  { id := "zip244-prepared-sapling-binding-output-only", expected := "accepted",
    outcome := preparedSaplingBindingOutcome, passed := preparedSaplingBindingUse },
  { id := "zip244-prepared-orchard-action-index-1", expected := "accepted",
    outcome := preparedOrchardActionOutcome, passed := preparedOrchardActionUse },
  { id := "zip244-prepared-orchard-binding", expected := "accepted",
    outcome := preparedOrchardBindingOutcome, passed := preparedOrchardBindingUse },
  { id := "zip244-prepared-coinbase-sapling-binding", expected := "accepted",
    outcome := preparedCoinbaseSaplingBindingOutcome, passed := preparedCoinbaseSaplingBindingUse }
]

private def preparedUseNegativeGuardResults : List PreparedUseGuardResult := [
  { id := "zip244-prepared-sapling-spend-index-2-missing-authorization",
    expected := "missing-authorization", outcome := preparedSaplingSpendMissingAuthorizationOutcome,
    passed := preparedSaplingSpendMissingAuthorization },
  { id := "zip244-prepared-sapling-binding-absent-missing-authorization",
    expected := "missing-authorization", outcome := preparedSaplingBindingMissingAuthorizationOutcome,
    passed := preparedSaplingBindingMissingAuthorization },
  { id := "zip244-prepared-orchard-action-index-2-missing-authorization",
    expected := "missing-authorization", outcome := preparedOrchardActionMissingAuthorizationOutcome,
    passed := preparedOrchardActionMissingAuthorization },
  { id := "zip244-prepared-orchard-binding-absent-missing-authorization",
    expected := "missing-authorization", outcome := preparedOrchardBindingMissingAuthorizationOutcome,
    passed := preparedOrchardBindingMissingAuthorization }
]
private def preparedContextGuardResults : List PreparedUseGuardResult := [
  checkedContextResult "zip244-prepared-prefix-altered-output-refusal" "predecessor-mismatch-1"
    alteredPredecessorOutputOutcome,
  checkedContextResult "zip244-prepared-prefix-identity-refusal" "predecessor-mismatch-1"
    wrongPredecessorIdentityOutcome,
  checkedContextResult "zip244-prepared-prefix-reordered-refusal" "predecessor-mismatch-0"
    reorderedPrefixOutcome,
  checkedContextResult "zip244-prepared-prefix-forward-missing-utxo" "preparation-missing-utxo"
    forwardReferenceOutcome,
  checkedContextResult "zip244-mixed-legacy-prefix-double-sha" "accepted" mixedLegacyDoubleShaOutcome,
  checkedContextResult "zip244-mixed-legacy-prefix-wrong-domain-refusal" "predecessor-mismatch-1"
    mixedLegacyWrongDomainOutcome
]


private def preparedUseGuardResultJson (result : PreparedUseGuardResult) : String :=
  "{\"id\":\"" ++ result.id ++ "\",\"expected\":\"" ++ result.expected ++ "\",\"outcome\":\"" ++
    result.outcome ++ "\",\"passed\":" ++ (if result.passed then "true}" else "false}")

private def preparedUseGuardResultsJson (results : List PreparedUseGuardResult) : String :=
  String.intercalate "," (results.map preparedUseGuardResultJson)

private def preparedGuardReportJson : String :=
  "{\"aggregate\":[" ++ preparedUseGuardResultsJson preparedAggregateGuardResults ++ "],\"uses\":[" ++
    preparedUseGuardResultsJson preparedUseGuardResults ++ "],\"refusals\":[" ++
      preparedUseGuardResultsJson preparedUseNegativeGuardResults ++ "],\"context\":[" ++
        preparedUseGuardResultsJson preparedContextGuardResults ++ "]}"

#eval IO.println ("ZIP244_PREPARED_USE_GUARDS " ++ preparedGuardReportJson)


/-- The public witness above covers ordinary shielded use with transparent
inputs, output-only Sapling binding, Orchard action authorization, and the
coinbase placeholder. This helper retains direct wire-use coverage. -/
private def realShieldedUses : Bool :=
  let context : Zcash.Transaction.SignatureDigest.V5.Context := { target := .shielded, previousOutputs := [] }
  let outputOnly :=
    common ++ ByteArray.mk #[0, 0, 0, 1] ++ saplingOutput ++ fill 8 0 ++ fill 192 0xc0 ++ fill 64 0xd0 ++
      ByteArray.mk #[0]
  let orchardOnly :=
    common ++ ByteArray.mk #[0, 0, 0, 0] ++ orchardOutputUse
  (match Zcash.Transaction.V5.decodeExact ⟨outputOnly, 0, outputOnly.size⟩ with
    | .ok view =>
        (match shieldedUseDigest discriminatingHash view prepared .saplingBinding [] with | .ok _ => true | _ => false) &&
          (match Zcash.Transaction.SignatureDigest.V5.digest discriminatingHash view context with | .ok _ => true | _ => false)
    | .error _ => false) &&
  (match Zcash.Transaction.V5.decodeExact ⟨orchardOnly, 0, orchardOnly.size⟩ with
    | .ok view => match shieldedUseDigest discriminatingHash view prepared (.orchardAction 0) [] with
      | .ok _ => true | _ => false
    | .error _ => false)

#guard realShieldedUses

end Tests.Zip244History
