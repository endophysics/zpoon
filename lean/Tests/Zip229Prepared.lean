module

import Zcash.Primitives.Blake2b256.Batch.Proofs
import Zcash.Runtime.Historical.Protocol
import Zcash.Validation.Historical.V6PreparedSigningStaged
meta import Zcash.Primitives.Blake2b256.Batch.Proofs
meta import Zcash.Runtime.Historical.Protocol
meta import Zcash.Validation.Historical.V6PreparedSigningStaged

namespace Tests.Zip229Prepared

open Zcash.Network.Historical
open Zcash.Primitives.Blake2b256
open Zcash.Types
open Zcash.Upgrades.Historical
open Zcash.Validation.Historical
open Zcash.Validation.Historical.V6SignatureDigest

private def fill (size : Nat) (byte : UInt8) : ByteArray := ⟨Array.replicate size byte⟩

private def profile : Profile :=
  { profileId := "zip229-prepared"
    profileSha256 := ""
    zebraCompatible := true
    consensus :=
      { genesis :=
          { blockHash := 0, rawSha256 := 0, rawHex := "", emptySproutRoot := 0
            emptySproutFrontier := ByteArray.empty, emptySaplingRoot := 0
            emptySaplingFrontier := ByteArray.empty }
        activations :=
          { overwinter := some 1, sapling := some 2, blossom := some 3, heartwood := some 4
            canopy := some 5, nu5 := some 6, nu6 := some 7, nu6_1 := some 8, nu6_2 := some 9
            nu6_3 := some 10, nu7 := some 12 }
        pow :=
          { equihashN := 48, equihashK := 5, powLimit := 65535, averagingWindow := 17
            maxAdjustUp := 16, maxAdjustDown := 32, preBlossomSpacing := 150
            postBlossomSpacing := 75, noRetargeting := true, minDifficultyAfterParentHeight := none }
        subsidy :=
          { maxMoney := 2_100_000_000_000_000, maxSubsidy := 0, slowStartInterval := 0
            preBlossomHalvingInterval := 24, postBlossomHalvingInterval := 48, coinbaseMaturity := 100
            coinbaseMustBeShielded := false, founders := #[], fundingPeriodLength := 1
            fundingStreams := #[] }
        exceptions :=
          { localFutureSeconds := 0, mtpFutureFirstHeight := none, mtpFutureSeconds := 0
            zip209Enabled := false, sproutBalanceCheckpoint := none }
        nu7 := some ⟨0, 12⟩ } }

private def emptyBlock : Zcash.Primitives.Historical.Block :=
  { rawSha256 := 0, hash := 0, parentHash := 0, version := 4, time := 0, nBits := 0x0300ffff
    merkleRoot := 0, commitment := 0, rawSize := 0, transactions := [] }

private def baseState : State :=
  { genesisState profile emptyBlock 0 with height := 9 }

private def laterState : State := { baseState with height := 12 }

private def branchWire (branch : Nat) : ByteArray :=
  ByteArray.mk #[UInt8.ofNat branch, UInt8.ofNat (branch / 256),
    UInt8.ofNat (branch / 65536), UInt8.ofNat (branch / 16777216)]

private def commonV6 (branch : Nat) : ByteArray :=
  ByteArray.mk #[6, 0, 0, 0x80, 0x98, 0xb6, 0x84, 0xd8] ++ branchWire branch ++
    ByteArray.mk #[0, 0, 0, 0, 0, 0, 0, 0]

private def commonV5 (branch : Nat) : ByteArray :=
  ByteArray.mk #[5, 0, 0, 0x80, 0x0a, 0x27, 0xa7, 0x26] ++ branchWire branch ++
    ByteArray.mk #[0, 0, 0, 0, 0, 0, 0, 0]

private def amountWire (value : UInt8) : ByteArray :=
  ByteArray.mk #[value, 0, 0, 0, 0, 0, 0, 0]

private def indexZero : ByteArray := ByteArray.mk #[0, 0, 0, 0]
private def indexOne : ByteArray := ByteArray.mk #[1, 0, 0, 0]
private def finalSequence : ByteArray := ByteArray.mk #[0xff, 0xff, 0xff, 0xff]

private def wireInputAt (hash : Hash32) (index : ByteArray) (script : ByteArray := ByteArray.empty) : ByteArray :=
  hash.toWireBytes ++ index ++ (ByteArray.empty.push (UInt8.ofNat script.size)) ++ script ++ finalSequence

private def wireInput (hash : Hash32) (script : ByteArray := ByteArray.empty) : ByteArray :=
  wireInputAt hash indexZero script

private def wireOutput (value : UInt8) (script : ByteArray) : ByteArray :=
  amountWire value ++ (ByteArray.empty.push (UInt8.ofNat script.size)) ++ script

private def scriptA : ByteArray := ByteArray.mk #[0x51]
private def scriptB : ByteArray := ByteArray.mk #[0xa9, 0x14] ++ fill 20 0x52 ++ ByteArray.mk #[0x87]
private def scriptMutation : ByteArray := scriptB.set! 2 0x53

private def coinbaseInput (height : Nat) : ByteArray :=
  Hash32.zero.toWireBytes ++ ByteArray.mk #[0xff, 0xff, 0xff, 0xff] ++
    ByteArray.mk #[2, UInt8.ofNat (0x50 + height), 0] ++ finalSequence

private def saplingOutput : ByteArray :=
  fill 32 0x44 ++ fill 32 0x45 ++ fill 32 0x46 ++ fill 580 0x47 ++ fill 80 0x48

private def saplingOutputOnlyBindingSignature : ByteArray := fill 64 0xd0

private def outputOnlySapling : ByteArray :=
  ByteArray.mk #[0, 1] ++ saplingOutput ++ fill 8 0 ++ fill 192 0xc0 ++ saplingOutputOnlyBindingSignature

private def saplingSpendSignature : ByteArray := fill 64 0x55
private def saplingOrdinalOneSignature : ByteArray := fill 64 0x57
private def saplingBindingSignature : ByteArray := fill 64 0x56
private def orchardActionSignature : ByteArray := fill 64 0x65
private def orchardOrdinalOneSignature : ByteArray := fill 64 0x67
private def orchardBindingSignature : ByteArray := fill 64 0x66
private def ironwoodActionSignature : ByteArray := fill 64 0x75
private def ironwoodOrdinalOneSignature : ByteArray := fill 64 0x77
private def ironwoodBindingSignature : ByteArray := fill 64 0x76

/-- One Sapling spend supplies both its exact authorization signature and a
separate binding field. -/
private def saplingSpendUse : ByteArray :=
  ByteArray.mk #[1] ++ fill 96 0x51 ++ ByteArray.mk #[0] ++ fill 8 0 ++ Hash32.zero.toWireBytes ++
    fill 192 0x53 ++ saplingSpendSignature ++ saplingBindingSignature

/-- The two action pools have distinct raw fields and signatures. Output-only
flags and the canonical one-Action proof length are required by preparation;
no part of the authored proof is represented as cryptographically valid. -/
private def actionComponent (action proof : UInt8) (signature binding : ByteArray) : ByteArray :=
  ByteArray.mk #[1] ++ fill 820 action ++ ByteArray.mk #[2] ++ fill 8 0 ++
    Zcash.Pools.Orchard.Historical.emptyRoot.toWireBytes ++ ByteArray.mk #[0xfd, 0x80, 0x13] ++
      fill 4992 proof ++ signature ++ binding

private def orchardUse : ByteArray :=
  actionComponent 0x61 0x62 orchardActionSignature orchardBindingSignature

private def ironwoodUse : ByteArray :=
  actionComponent 0x71 0x72 ironwoodActionSignature ironwoodBindingSignature

/-- Two source-distinct authorizations per indexed family exercise the actual
prepared locator without claiming that the arbitrary proof bytes verify. -/
private def indexedSaplingUse : ByteArray :=
  ByteArray.mk #[2] ++ fill 96 0x51 ++ fill 96 0x52 ++ ByteArray.mk #[0] ++ fill 8 0 ++
    Hash32.zero.toWireBytes ++ fill 192 0x53 ++ fill 192 0x54 ++
      saplingSpendSignature ++ saplingOrdinalOneSignature ++ saplingBindingSignature

private def indexedActionComponent (first second proof : UInt8)
    (firstSignature secondSignature binding : ByteArray) : ByteArray :=
  ByteArray.mk #[2] ++ fill 820 first ++ fill 820 second ++ ByteArray.mk #[2] ++ fill 8 0 ++
    Zcash.Pools.Orchard.Historical.emptyRoot.toWireBytes ++ ByteArray.mk #[0xfd, 0x60, 0x1c] ++
      fill 7264 proof ++ firstSignature ++ secondSignature ++ binding

private def indexedOrchardUse : ByteArray :=
  indexedActionComponent 0x61 0x63 0x62 orchardActionSignature orchardOrdinalOneSignature
    orchardBindingSignature

private def indexedIronwoodUse : ByteArray :=
  indexedActionComponent 0x71 0x73 0x72 ironwoodActionSignature ironwoodOrdinalOneSignature
    ironwoodBindingSignature

private def parentPoint : OutPoint := { hash := 10, index := 0 }
private def parentOutput : Output := { value := 11, scriptPubKey := scriptA }
private def suppliedParentPoint : OutPoint := { hash := 11, index := 0 }
private def suppliedParentOutput : Output := { value := 13, scriptPubKey := scriptA }

private def legacyHash : LegacyHash := fun bytes =>
  ⟨⟨Array.replicate 32 (UInt8.ofNat (bytes.data.foldl (fun n b => (n * 17 + b.toNat) % 251) 0))⟩,
    by simp only [ByteArray.size, Array.size_replicate]⟩

private def score (bytes : ByteArray) : Nat :=
  bytes.data.foldl (fun total byte => (total * 19 + byte.toNat) % 251) 0

/-- Nonconstant and parameter-sensitive fixture interpretation only. It makes
message and personalization substitutions observable without claiming a native
BLAKE2b implementation. -/
private def discriminatingHash : Interpretation := fun person message =>
  ⟨⟨Array.replicate 32 (UInt8.ofNat ((score person.1 + score message) % 256))⟩,
    by simp only [ByteArray.size, Array.size_replicate]⟩

private def v6Branch : Nat := branchId .nu6_3

private def coinbaseRaw (branch : Nat := v6Branch) (height : Nat := 10)
    (orchard : ByteArray := ByteArray.mk #[0]) (ironwood : ByteArray := ByteArray.mk #[0])
    (value : UInt8 := 0) : ByteArray :=
  let common := (commonV6 branch).set! 16 (UInt8.ofNat height)
  common ++ ByteArray.mk #[1] ++ coinbaseInput height ++ ByteArray.mk #[1] ++ wireOutput value scriptA ++
    outputOnlySapling ++ orchard ++ ironwood

private def predecessorRaw (branch : Nat) (value : UInt8) (script : ByteArray) : ByteArray :=
  commonV6 branch ++ ByteArray.mk #[1] ++ wireInput parentPoint.hash ++ ByteArray.mk #[2] ++
    wireOutput 0 scriptA ++ wireOutput value script ++ ByteArray.mk #[0, 0, 0, 0]

private def v5PredecessorRaw : ByteArray :=
  commonV5 v6Branch ++ ByteArray.mk #[1] ++ wireInput parentPoint.hash ++ ByteArray.mk #[2] ++
    wireOutput 0 scriptA ++ wireOutput 11 scriptB ++ ByteArray.mk #[0, 0, 0]

private def v6HashOf (raw : ByteArray) : Hash32 :=
  match Zcash.Transaction.V6.decodeExact ⟨raw, 0, raw.size⟩ with
  | .ok view =>
      match Zcash.Validation.Historical.V6ComputedProjection.fromView discriminatingHash view with
      | .ok transaction => transaction.hash
      | .error _ => 0
  | .error _ => 0

private def v5HashOf (raw : ByteArray) : Hash32 :=
  match Zcash.Transaction.V5.decodeExact ⟨raw, 0, raw.size⟩ with
  | .ok view =>
      match Zcash.Validation.Historical.V5ComputedProjection.fromView discriminatingHash 1 view with
      | .ok transaction => transaction.hash
      | .error _ => 0
  | .error _ => 0

private def selectedRawPrefix (branch : Nat) (predecessor : Hash32)
    (scriptSig : ByteArray := ByteArray.empty) : ByteArray :=
  commonV6 branch ++ ByteArray.mk #[2] ++ wireInput suppliedParentPoint.hash ++
    wireInputAt predecessor indexOne scriptSig ++ ByteArray.mk #[1] ++ wireOutput 0 scriptA

private def selectedRaw (branch : Nat) (predecessor : Hash32) (scriptSig : ByteArray := ByteArray.empty) :
    ByteArray :=
  selectedRawPrefix branch predecessor scriptSig ++ saplingSpendUse ++ orchardUse ++ ironwoodUse

private def indexedSelectedRaw (branch : Nat) (predecessor : Hash32) : ByteArray :=
  selectedRawPrefix branch predecessor ++ indexedSaplingUse ++ indexedOrchardUse ++ indexedIronwoodUse

private def rawHeader : ByteArray :=
  ByteArray.mk #[4, 0, 0, 0] ++ fill 32 0 ++ fill 32 0 ++ fill 32 0 ++
    ByteArray.mk #[1, 0, 0, 0, 0xff, 0xff, 0, 3] ++ fill 32 0 ++ ByteArray.mk #[0]

private def sourceRawFor (value : UInt8) (script : ByteArray) (scriptSig : ByteArray := ByteArray.empty)
    (branch : Nat := v6Branch) (height : Nat := 10) (minerFees : UInt8 := 24) : ByteArray :=
  let predecessor := predecessorRaw branch value script
  -- The whole candidate pays the two parent inputs (11 + 13) as fees.
  rawHeader ++ ByteArray.mk #[3] ++ coinbaseRaw branch height (value := minerFees) ++ predecessor ++
    selectedRaw branch (v6HashOf predecessor) scriptSig

private def sourceRaw : ByteArray := sourceRawFor 11 scriptB

private def indexedSourceRaw : ByteArray :=
  let predecessor := predecessorRaw v6Branch 11 scriptB
  rawHeader ++ ByteArray.mk #[3] ++ coinbaseRaw v6Branch 10 (value := 24) ++ predecessor ++
    indexedSelectedRaw v6Branch (v6HashOf predecessor)
private def scriptMutatedRaw : ByteArray := sourceRawFor 11 scriptMutation
private def amountMutatedRaw : ByteArray := sourceRawFor 10 scriptB
private def inputScriptMutatedRaw : ByteArray := sourceRawFor 11 scriptB (ByteArray.mk #[0x30, 0x03])
private def wrongBranchRaw : ByteArray :=
  sourceRawFor 11 scriptB ByteArray.empty (v6Branch + 1)

-- At NU7 the configured fee split leaves ten of those 24 zatoshis to the miner.
private def laterRaw : ByteArray := sourceRawFor 11 scriptB ByteArray.empty (branchId .nu7) 13 10

private def mixedV5Raw : ByteArray :=
  rawHeader ++ ByteArray.mk #[3] ++ coinbaseRaw (value := 24) ++ v5PredecessorRaw ++
    selectedRaw v6Branch (v5HashOf v5PredecessorRaw)

private def headerProjection (rawSize : Nat) : Zcash.Primitives.Historical.Block :=
  { rawSha256 := 41, hash := 42, parentHash := 0, version := 4, time := 1, nBits := 0x0300ffff
    merkleRoot := 0, commitment := 0, rawSize, transactions := [] }

private def projectTransactions (index : Nat) : List Zcash.Transaction.Supported.View → Option (List Transaction)
  | [] => some []
  | .v5 view :: rest =>
      match Zcash.Validation.Historical.V5ComputedProjection.fromView discriminatingHash index view,
          projectTransactions (index + 1) rest with
      | .ok transaction, some transactions => some (transaction :: transactions)
      | _, _ => none
  | .v6 view :: rest =>
      match Zcash.Validation.Historical.V6ComputedProjection.fromView discriminatingHash view,
          projectTransactions (index + 1) rest with
      | .ok transaction, some transactions => some (transaction :: transactions)
      | _, _ => none
  | _ :: _ => none

private def blockFromRaw (raw : ByteArray) : Zcash.Primitives.Historical.Block :=
  match Zcash.Block.Supported.decodeExact ⟨raw, 0, raw.size⟩ with
  | .ok view =>
      match projectTransactions 0 view.transactions with
      | some transactions => { headerProjection raw.size with transactions }
      | none => headerProjection raw.size
  | .error _ => headerProjection raw.size

private def sourceBlock := blockFromRaw sourceRaw
private def indexedSourceBlock := blockFromRaw indexedSourceRaw
private def scriptMutatedBlock := blockFromRaw scriptMutatedRaw
private def amountMutatedBlock := blockFromRaw amountMutatedRaw
private def inputScriptMutatedBlock := blockFromRaw inputScriptMutatedRaw
private def wrongBranchBlock := blockFromRaw wrongBranchRaw
private def mixedV5Block := blockFromRaw mixedV5Raw
private def laterBlock := blockFromRaw laterRaw

private def fixtureUtxos : UtxoTable :=
  ((∅ : UtxoTable).insert parentPoint
    { point := parentPoint, output := parentOutput, originHeight := 0, coinbase := false, originVersion := 5 }).insert
      suppliedParentPoint
      { point := suppliedParentPoint, output := suppliedParentOutput, originHeight := 0,
        coinbase := false, originVersion := 5 }

private def fixtureState : State := { baseState with utxos := fixtureUtxos }
private def laterFixtureState : State := { laterState with utxos := fixtureUtxos }

/-- These alter only the supplied earlier DTO. The raw source and selected
transaction record stay fixed, so predecessor verification must reject ordinal 1. -/
private def forgedPredecessorBlock (alter : Transaction → Transaction) :
    Zcash.Primitives.Historical.Block :=
  match sourceBlock.transactions with
  | coinbase :: predecessor :: selected :: [] =>
      { sourceBlock with transactions := [coinbase, alter predecessor, selected] }
  | _ => sourceBlock

private def forgedPredecessorIdentity : Zcash.Primitives.Historical.Block :=
  forgedPredecessorBlock fun predecessor => { predecessor with hash := predecessor.hash + 1 }

private def forgedPredecessorAmount : Zcash.Primitives.Historical.Block :=
  forgedPredecessorBlock fun predecessor =>
    { predecessor with
      outputs := predecessor.outputs.mapIdx fun i out => if i = 1 then { out with value := out.value - 1 } else out
      outputsBounded := by simpa using predecessor.outputsBounded }

private def forgedPredecessorScript : Zcash.Primitives.Historical.Block :=
  forgedPredecessorBlock fun predecessor =>
    { predecessor with
      outputs := predecessor.outputs.mapIdx fun i out => if i = 1 then { out with scriptPubKey := scriptMutation } else out
      outputsBounded := by simpa using predecessor.outputsBounded }

private def request : TransparentRequest :=
  { requestId := 17
    inputIndex := 1
    signature := ByteArray.mk #[0x30, 0x44]
    hashType := 1
    hashTypeByte := 1
    signatureWithHashType := ByteArray.mk #[0x30, 0x44, 1] }

private def malformedRequest : TransparentRequest :=
  { request with signatureWithHashType := ByteArray.mk #[0x30, 0x44, 2] }

private def runTransparent (raw : ByteArray) (block : Zcash.Primitives.Historical.Block) (state : State := fixtureState) :
    Except Error Zcash.Transaction.SignatureDigest.V6.Signature :=
  preparedTransparentAtRaw legacyHash discriminatingHash raw state block 1 2 request

private def preparedUses : Bool :=
  match preparedContextAtRaw legacyHash discriminatingHash sourceRaw fixtureState sourceBlock 1 2,
      runTransparent sourceRaw sourceBlock,
      preparedShieldedUseAtRaw legacyHash discriminatingHash sourceRaw fixtureState sourceBlock 1 2 (.saplingSpend 0),
      preparedShieldedUseAtRaw legacyHash discriminatingHash sourceRaw fixtureState sourceBlock 1 2 .saplingBinding,
      preparedShieldedUseAtRaw legacyHash discriminatingHash sourceRaw fixtureState sourceBlock 1 2 (.orchardAction 0),
      preparedShieldedUseAtRaw legacyHash discriminatingHash sourceRaw fixtureState sourceBlock 1 2 .orchardBinding,
      preparedShieldedUseAtRaw legacyHash discriminatingHash sourceRaw fixtureState sourceBlock 1 2 (.ironwoodAction 0),
      preparedShieldedUseAtRaw legacyHash discriminatingHash sourceRaw fixtureState sourceBlock 1 2 .ironwoodBinding,
      preparedShieldedAuthorizationAtRaw legacyHash discriminatingHash sourceRaw fixtureState sourceBlock 1 2 (.saplingSpend 0),
      preparedShieldedAuthorizationAtRaw legacyHash discriminatingHash sourceRaw fixtureState sourceBlock 1 2 .saplingBinding,
      preparedShieldedAuthorizationAtRaw legacyHash discriminatingHash sourceRaw fixtureState sourceBlock 1 2 (.orchardAction 0),
      preparedShieldedAuthorizationAtRaw legacyHash discriminatingHash sourceRaw fixtureState sourceBlock 1 2 .orchardBinding,
      preparedShieldedAuthorizationAtRaw legacyHash discriminatingHash sourceRaw fixtureState sourceBlock 1 2 (.ironwoodAction 0),
      preparedShieldedAuthorizationAtRaw legacyHash discriminatingHash sourceRaw fixtureState sourceBlock 1 2 .ironwoodBinding with
  | .ok (view, prepared, [supplied, resolved]), .ok _, .ok _, .ok _, .ok _, .ok _, .ok _, .ok _,
      .ok saplingSpend, .ok saplingBinding, .ok orchardAction, .ok orchardBinding,
      .ok ironwoodAction, .ok ironwoodBinding =>
      prepared.era == .nu6_3 && view.inputs.length == 2 && supplied == suppliedParentOutput &&
        resolved.value == 11 && resolved.scriptPubKey == scriptB &&
          saplingSpend.extract sourceRaw == saplingSpendSignature &&
            saplingBinding.extract sourceRaw == saplingBindingSignature &&
              orchardAction.extract sourceRaw == orchardActionSignature &&
                orchardBinding.extract sourceRaw == orchardBindingSignature &&
                  ironwoodAction.extract sourceRaw == ironwoodActionSignature &&
                    ironwoodBinding.extract sourceRaw == ironwoodBindingSignature
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _ => false

private def transparentMutation (raw : ByteArray) (block : Zcash.Primitives.Historical.Block) :
    Option Zcash.Transaction.SignatureDigest.V6.Signature :=
  (runTransparent raw block).toOption

private def scriptMutationChangesDigest : Bool :=
  match transparentMutation sourceRaw sourceBlock, transparentMutation scriptMutatedRaw scriptMutatedBlock with
  | some original, some altered => original.raw != altered.raw
  | _, _ => false

private def amountMutationChangesDigest : Bool :=
  match transparentMutation sourceRaw sourceBlock, transparentMutation amountMutatedRaw amountMutatedBlock with
  | some original, some altered => original.raw != altered.raw
  | _, _ => false

/-- `scriptSig` remains source-projected but does not replace the resolved outer
scriptPubKey in a V6 transparent digest. -/
private def inputScriptMutationPreservesDigest : Bool :=
  match transparentMutation sourceRaw sourceBlock,
      transparentMutation inputScriptMutatedRaw inputScriptMutatedBlock with
  | some original, some altered => original.raw == altered.raw
  | _, _ => false

private def v6Predecessor : Bool :=
  match preparedContextAtRaw legacyHash discriminatingHash sourceRaw fixtureState sourceBlock 1 2 with
  | .ok (_, _, [supplied, resolved]) =>
      supplied == suppliedParentOutput && resolved.value == 11 && resolved.scriptPubKey == scriptB
  | _ => false

/-- The selected transaction spends a supplied parent first and output ordinal
one of the preceding computed V6 DTO second; preparation retains that order. -/
private def multiOutputOrdinalAndSuppliedParent : Bool :=
  match preparedContextAtRaw legacyHash discriminatingHash sourceRaw fixtureState sourceBlock 1 2,
      sourceBlock.transactions with
  | .ok (view, _, [supplied, predecessorOutput]), _ :: predecessor :: selected :: [] =>
      view.inputs.length == 2 && supplied == suppliedParentOutput &&
        predecessorOutput.value == 11 && predecessorOutput.scriptPubKey == scriptB &&
          selected.inputs.map (fun input => input.point) ==
            [suppliedParentPoint, { hash := predecessor.hash, index := 1 }]
  | _, _ => false

/-- The endpoint has only the actual prepared vector. These explicit
adversarial contexts demonstrate the selected two-entry order without claiming
the adapter accepts a caller-supplied vector. -/
private def adversarialContextVectors : Bool :=
  match preparedContextAtRaw legacyHash discriminatingHash sourceRaw fixtureState sourceBlock 1 2,
      runTransparent sourceRaw sourceBlock with
  | .ok (view, prepared, [supplied, predecessorOutput]), .ok actual =>
      match rawDigest discriminatingHash view prepared (transparentContext request [supplied, predecessorOutput]),
          rawDigest discriminatingHash view prepared (transparentContext request [predecessorOutput, supplied]),
          rawDigest discriminatingHash view prepared (transparentContext request [supplied]) with
      | .ok ordered, .ok swapped, .error (.digest .contextLength) =>
          actual.raw == ordered.raw && swapped.raw != ordered.raw
      | _, _, _ => false
  | _, _ => false

/-- Actual preparation accepts a V5 predecessor under the NU6.3 branch and
resolves its original second output into the selected V6 signing vector. -/
private def v5PredecessorPrefix : Bool :=
  match preparedContextAtRaw legacyHash discriminatingHash mixedV5Raw fixtureState mixedV5Block 1 2,
      runTransparent mixedV5Raw mixedV5Block with
  | .ok (_, _, [supplied, resolved]), .ok _ =>
    supplied == suppliedParentOutput && resolved.value == 11 && resolved.scriptPubKey == scriptB
  | _, _ => false

private def laterPolicyAccepted : Bool :=
  match preparedContextAtRaw legacyHash discriminatingHash laterRaw laterFixtureState laterBlock 1 2 with
  | .ok (view, prepared, _) =>
      prepared.era == .nu7 && v6EraAllowed prepared && view.branchId.toNat == branchId .nu7 &&
        (runTransparent laterRaw laterBlock laterFixtureState).isOk
  | .error _ => false

private def wrongBranchRejected : Bool :=
  match preparedContextAtRaw legacyHash discriminatingHash wrongBranchRaw fixtureState wrongBranchBlock 1 2,
      preparedContextAtRaw legacyHash discriminatingHash sourceRaw fixtureState sourceBlock 1 2 with
  | .error (.preparation (.rejected .prepare .transactionVersion)), .ok (_, prepared, resolved) =>
    match Zcash.Block.Supported.decodeExact ⟨wrongBranchRaw, 0, wrongBranchRaw.size⟩ with
    | .ok block =>
      match block.transactions[2]? with
      | some (Zcash.Transaction.Supported.View.v6 view) =>
        match rawDigest discriminatingHash view prepared (transparentContext request resolved) with
        | .error .branch => true
        | _ => false
      | _ => false
    | .error _ => false
  | _, _ => false

private def forgedPredecessorRejected (forged : Zcash.Primitives.Historical.Block) : Bool :=
  match preparedTransparentAtRaw legacyHash discriminatingHash sourceRaw fixtureState forged 1 2 request with
  | .error (.prepared (.predecessor (.mismatch 1))) => true
  | _ => false

private def forgedPredecessorIdentityRejected : Bool :=
  forgedPredecessorRejected forgedPredecessorIdentity

private def forgedPredecessorAmountRejected : Bool :=
  forgedPredecessorRejected forgedPredecessorAmount

private def forgedPredecessorScriptRejected : Bool :=
  forgedPredecessorRejected forgedPredecessorScript

/-- V6 preflight is valid at NU6.3; replacing its independently-derived
candidate era with an earlier policy is refused before the signing core. -/
private def pastPolicyEraRejected : Bool :=
  match preparedContextAtRaw legacyHash discriminatingHash sourceRaw fixtureState sourceBlock 1 2 with
  | .ok (view, prepared, resolved) =>
      match rawDigest discriminatingHash view { prepared with era := .nu5 }
          (transparentContext request resolved) with
      | .error .era => true
      | _ => false
  | .error _ => false

private def preActivationActivations :=
  { fixtureState.profile.consensus.activations with nu6_3 := some 11 }

private def preActivationConsensus :=
  { fixtureState.profile.consensus with activations := preActivationActivations }

private def preActivationProfile :=
  { fixtureState.profile with consensus := preActivationConsensus }

private def preActivationState : State := { fixtureState with profile := preActivationProfile }

/-- Before NU6.3, the same decoded V6 source reaches the actual preparation
format boundary rather than a synthetic era guard. -/
private def preActivationFormatRejected : Bool :=
  match preparedTransparentAtRaw legacyHash discriminatingHash sourceRaw preActivationState sourceBlock 1 2 request with
  | .error (.prepared (.preparation (.rejected .prepare .transactionVersion))) => true
  | _ => false

private def coinbaseBinding (raw : ByteArray) (use : ShieldedUse) (signature : ByteArray) : Bool :=
  let block := blockFromRaw raw
  match preparedContextAtRaw legacyHash discriminatingHash raw fixtureState block 1 0,
      preparedShieldedUseAtRaw legacyHash discriminatingHash raw fixtureState block 1 0 use,
      preparedShieldedAuthorizationAtRaw legacyHash discriminatingHash raw fixtureState block 1 0 use with
  | .ok (view, _, []), .ok digest, .ok span =>
    span.extract raw == signature && digest.raw == (Zcash.Transaction.Identity.V6.digest discriminatingHash view).raw
  | _, _, _ => false

private def coinbaseSaplingBinding : Bool :=
  coinbaseBinding sourceRaw .saplingBinding saplingOutputOnlyBindingSignature

private def coinbaseIronwoodBinding : Bool :=
  let raw := rawHeader ++ ByteArray.mk #[1] ++ coinbaseRaw v6Branch 10 (ByteArray.mk #[0]) ironwoodUse
  coinbaseBinding raw .ironwoodBinding ironwoodBindingSignature

private def noOrchardCoinbaseUse : Bool :=
  let tx := coinbaseRaw v6Branch 10 orchardUse
  let raw := rawHeader ++ ByteArray.mk #[1] ++ tx
  match preparedContextAtRaw legacyHash discriminatingHash raw fixtureState (blockFromRaw raw) 1 0,
      Zcash.Transaction.V6.decodeExact ⟨tx, 0, tx.size⟩,
      preparedContextAtRaw legacyHash discriminatingHash sourceRaw fixtureState sourceBlock 1 0 with
  | .error (.preparation (.rejected .prepare .coinbase)), .ok coinbase, .ok (_, prepared, []) =>
      match shieldedUseDigest discriminatingHash coinbase prepared .orchardBinding [] with
      | .error .disallowedCoinbaseUse => true
      | _ => false
  | _, _, _ => false

private def badSuffixRejected : Bool :=
  match preparedTransparentAtRaw legacyHash discriminatingHash sourceRaw fixtureState sourceBlock 1 2 malformedRequest with
  | .error .requestSuffix => true
  | _ => false

private def missingAuthorizationRejected : Bool :=
  match preparedShieldedUseAtRaw legacyHash discriminatingHash sourceRaw fixtureState sourceBlock 1 2
      (.saplingSpend 1) with
  | .error .missingAuthorization => true
  | _ => false

private def secondRequest : TransparentRequest :=
  { requestId := 18
    inputIndex := request.inputIndex
    signature := ByteArray.mk #[0x30, 0x45]
    hashType := request.hashType
    hashTypeByte := request.hashTypeByte
    signatureWithHashType := ByteArray.mk #[0x30, 0x45, 1] }

private def scopeIs (scope : Zcash.Transaction.Digest.V5.Staged.Scope)
    (job occurrence index signingRequest : Nat) : Bool :=
  scope.job == job && scope.occurrence == occurrence && scope.index == index &&
    scope.signingRequest == some signingRequest && scope.version == some 6

/-- Every request remains separately scoped by job, selected occurrence, input
or use-site ordinal, V6 version, and either Script request ID or shielded role. -/
private def stagedPlanScopes : Bool :=
  match Zcash.Validation.Historical.V6SignatureDigest.Staged.planAtRaw
      legacyHash discriminatingHash sourceRaw fixtureState sourceBlock 1 229 2 (.transparent request),
      Zcash.Validation.Historical.V6SignatureDigest.Staged.planAtRaw
      legacyHash discriminatingHash sourceRaw fixtureState sourceBlock 1 229 2 (.transparent secondRequest),
      Zcash.Validation.Historical.V6SignatureDigest.Staged.planAtRaw
      legacyHash discriminatingHash sourceRaw fixtureState sourceBlock 1 229 2 (.shielded (.saplingSpend 0)),
      Zcash.Validation.Historical.V6SignatureDigest.Staged.planAtRaw
      legacyHash discriminatingHash sourceRaw fixtureState sourceBlock 1 229 2 (.shielded .saplingBinding),
      Zcash.Validation.Historical.V6SignatureDigest.Staged.planAtRaw
      legacyHash discriminatingHash sourceRaw fixtureState sourceBlock 1 229 2 (.shielded (.orchardAction 0)),
      Zcash.Validation.Historical.V6SignatureDigest.Staged.planAtRaw
      legacyHash discriminatingHash sourceRaw fixtureState sourceBlock 1 229 2 (.shielded .orchardBinding),
      Zcash.Validation.Historical.V6SignatureDigest.Staged.planAtRaw
      legacyHash discriminatingHash sourceRaw fixtureState sourceBlock 1 229 2 (.shielded (.ironwoodAction 0)),
      Zcash.Validation.Historical.V6SignatureDigest.Staged.planAtRaw
      legacyHash discriminatingHash sourceRaw fixtureState sourceBlock 1 229 2 (.shielded .ironwoodBinding) with
  | .ok first, .ok second, .ok saplingSpend, .ok saplingBinding, .ok orchardAction, .ok orchardBinding,
      .ok ironwoodAction, .ok ironwoodBinding =>
      scopeIs first.scope 229 2 1 34 && first.authorization.isNone &&
        scopeIs second.scope 229 2 1 36 && second.authorization.isNone &&
          scopeIs saplingSpend.scope 229 2 0 1 && saplingSpend.authorization.isSome &&
            scopeIs saplingBinding.scope 229 2 0 3 && saplingBinding.authorization.isSome &&
              scopeIs orchardAction.scope 229 2 0 5 && orchardAction.authorization.isSome &&
                scopeIs orchardBinding.scope 229 2 0 7 && orchardBinding.authorization.isSome &&
                  scopeIs ironwoodAction.scope 229 2 0 9 && ironwoodAction.authorization.isSome &&
                    scopeIs ironwoodBinding.scope 229 2 0 11 && ironwoodBinding.authorization.isSome
  | _, _, _, _, _, _, _, _ => false

private structure IndexedObserved where
  span : Zcash.Encoding.Fields.Span
  scope : Zcash.Transaction.Digest.V5.Staged.Scope
  digest : Zcash.Transaction.SignatureDigest.V6.Signature

private structure IndexedCase where
  id : String
  role : String
  occurrence : Nat
  index : Nat
  outcome : String
  observed : Option IndexedObserved

/-- Couple the public digest endpoint, original source locator, and staged
plan only when all three reach the same selected authorization field. -/
private def indexedCase (id role : String) (occurrence index : Nat) (use : ShieldedUse) : IndexedCase :=
  match preparedShieldedUseAtRaw legacyHash discriminatingHash indexedSourceRaw fixtureState indexedSourceBlock
      1 occurrence use,
      preparedShieldedAuthorizationAtRaw legacyHash discriminatingHash indexedSourceRaw fixtureState
        indexedSourceBlock 1 occurrence use,
      Zcash.Validation.Historical.V6SignatureDigest.Staged.planAtRaw legacyHash discriminatingHash
        indexedSourceRaw fixtureState indexedSourceBlock 1 229 occurrence (.shielded use) with
  | .ok digest, .ok span, .ok plan =>
      match plan.authorization with
      | some authorization =>
          if authorization == span then
            { id, role, occurrence, index, outcome := "accepted",
              observed := some { span, scope := plan.scope, digest } }
          else
            { id, role, occurrence, index, outcome := "other-error", observed := none }
      | none => { id, role, occurrence, index, outcome := "other-error", observed := none }
  | .error .missingAuthorization, .error .missingAuthorization, .error .missingAuthorization =>
      { id, role, occurrence, index, outcome := "missing-authorization", observed := none }
  | _, _, _ => { id, role, occurrence, index, outcome := "other-error", observed := none }

private def indexedCases : List IndexedCase := [
  indexedCase "zip229-indexed-sapling-spend-0" "sapling-spend" 2 0 (.saplingSpend 0),
  indexedCase "zip229-indexed-sapling-spend-1" "sapling-spend" 2 1 (.saplingSpend 1),
  indexedCase "zip229-indexed-sapling-spend-missing" "sapling-spend" 2 2 (.saplingSpend 2),
  indexedCase "zip229-indexed-sapling-spend-absent" "sapling-spend" 1 0 (.saplingSpend 0),
  indexedCase "zip229-indexed-orchard-action-0" "orchard-action" 2 0 (.orchardAction 0),
  indexedCase "zip229-indexed-orchard-action-1" "orchard-action" 2 1 (.orchardAction 1),
  indexedCase "zip229-indexed-orchard-action-missing" "orchard-action" 2 2 (.orchardAction 2),
  indexedCase "zip229-indexed-orchard-action-absent" "orchard-action" 1 0 (.orchardAction 0),
  indexedCase "zip229-indexed-ironwood-action-0" "ironwood-action" 2 0 (.ironwoodAction 0),
  indexedCase "zip229-indexed-ironwood-action-1" "ironwood-action" 2 1 (.ironwoodAction 1),
  indexedCase "zip229-indexed-ironwood-action-missing" "ironwood-action" 2 2 (.ironwoodAction 2),
  indexedCase "zip229-indexed-ironwood-action-absent" "ironwood-action" 1 0 (.ironwoodAction 0)
]

private def indexedOrdinalOne (role : String) (use : ShieldedUse) (signature : ByteArray)
    (request : Nat) : Bool :=
  let entry := indexedCase "" role 2 1 use
  entry.outcome == "accepted" &&
    match entry.observed with
    | some observed =>
        observed.span.extract indexedSourceRaw == signature &&
          scopeIs observed.scope 229 2 1 request
    | none => false

private def saplingOrdinalOne : Bool :=
  indexedOrdinalOne "sapling-spend" (.saplingSpend 1) saplingOrdinalOneSignature 13

private def orchardOrdinalOne : Bool :=
  indexedOrdinalOne "orchard-action" (.orchardAction 1) orchardOrdinalOneSignature 17

private def ironwoodOrdinalOne : Bool :=
  indexedOrdinalOne "ironwood-action" (.ironwoodAction 1) ironwoodOrdinalOneSignature 21

private def indexedMissingAuthorization (occurrence : Nat) (use : ShieldedUse) : Bool :=
  match preparedShieldedUseAtRaw legacyHash discriminatingHash indexedSourceRaw fixtureState indexedSourceBlock
      1 occurrence use,
      preparedShieldedAuthorizationAtRaw legacyHash discriminatingHash indexedSourceRaw fixtureState
        indexedSourceBlock 1 occurrence use,
      Zcash.Validation.Historical.V6SignatureDigest.Staged.planAtRaw legacyHash discriminatingHash
        indexedSourceRaw fixtureState indexedSourceBlock 1 229 occurrence (.shielded use) with
  | .error .missingAuthorization, .error .missingAuthorization, .error .missingAuthorization => true
  | _, _, _ => false

private def indexedMissingAuthorizationControls : Bool :=
  indexedMissingAuthorization 2 (.saplingSpend 2) &&
    indexedMissingAuthorization 1 (.saplingSpend 0) &&
      indexedMissingAuthorization 2 (.orchardAction 2) &&
        indexedMissingAuthorization 1 (.orchardAction 0) &&
          indexedMissingAuthorization 2 (.ironwoodAction 2) &&
            indexedMissingAuthorization 1 (.ironwoodAction 0)

private def stagedIdealSuccess : Bool :=
  match preparedTransparentAtRaw legacyHash discriminatingHash sourceRaw fixtureState sourceBlock 1 2 request,
      Zcash.Validation.Historical.V6SignatureDigest.Staged.preparedAtRawM (m := Id)
        (Zcash.Primitives.Blake2b256.Batch.ideal discriminatingHash)
        Zcash.Primitives.Blake2b256.Batch.maxInputBytes
        legacyHash discriminatingHash sourceRaw fixtureState sourceBlock 1 229 2 (.transparent request) with
  | .ok expected, .ok (actual, none) => actual.raw == expected.raw
  | _, _ => false

/-- A late policy/branch refusal occurs before a signing exchange is requested. -/
private def stagedLateFailureNoExchange : Bool := Id.run do
  let observe (_ : List Zcash.Primitives.Blake2b256.Batch.Request) :
      StateM Nat (List Zcash.Primitives.Blake2b256.Batch.Reply) := do
    modify Nat.succ
    pure []
  let (result, calls) :=
    (Zcash.Validation.Historical.V6SignatureDigest.Staged.preparedAtRawM observe
      Zcash.Primitives.Blake2b256.Batch.maxInputBytes
      legacyHash discriminatingHash wrongBranchRaw fixtureState wrongBranchBlock 1 229 2
      (.transparent request)).run 0
  return match result with
  | .error (.context (.prepared (.preparation (.rejected .prepare .transactionVersion)))) => calls == 0
  | _ => false

#guard preparedUses
#guard forgedPredecessorIdentityRejected
#guard forgedPredecessorAmountRejected
#guard forgedPredecessorScriptRejected
#guard stagedPlanScopes
#guard saplingOrdinalOne
#guard orchardOrdinalOne
#guard ironwoodOrdinalOne
#guard indexedMissingAuthorizationControls

private def optionalNatJson : Option Nat → String
  | some value => toString value
  | none => "null"

private def indexedObservedJson (observed : IndexedObserved) : String :=
  "{\"span\":{\"start\":" ++ toString observed.span.start ++ ",\"stop\":" ++
    toString observed.span.stop ++ ",\"wireHex\":\"" ++
      Zcash.Runtime.Historical.Protocol.hexOfBytes (observed.span.extract indexedSourceRaw) ++
    "\"},\"scope\":{\"job\":" ++ toString observed.scope.job ++ ",\"occurrence\":" ++
      toString observed.scope.occurrence ++ ",\"index\":" ++ toString observed.scope.index ++
      ",\"version\":" ++ optionalNatJson observed.scope.version ++ ",\"request\":" ++
        optionalNatJson observed.scope.signingRequest ++ "},\"digest\":\"" ++
          Zcash.Runtime.Historical.Protocol.hexOfBytes observed.digest.raw ++ "\"}"

private def indexedCaseJson (entry : IndexedCase) : String :=
  "{\"id\":\"" ++ entry.id ++ "\",\"request\":{\"job\":229,\"occurrence\":" ++
    toString entry.occurrence ++ ",\"version\":6,\"role\":\"" ++ entry.role ++ "\",\"index\":" ++
      toString entry.index ++ "},\"outcome\":\"" ++ entry.outcome ++ "\",\"observed\":" ++
        (match entry.observed with
        | some observed => indexedObservedJson observed
        | none => "null") ++ "}"

private def indexedReportJson : String :=
  "{\"sourceHex\":\"" ++ Zcash.Runtime.Historical.Protocol.hexOfBytes indexedSourceRaw ++
    "\",\"cases\":[" ++ String.intercalate "," (indexedCases.map indexedCaseJson) ++ "]}"

private structure Case where
  id : String
  expected : String
  outcome : String
  passed : Bool

private def result (id : String) (passed : Bool) : Case :=
  { id, expected := "accepted", outcome := if passed then "accepted" else "rejected", passed }

private def refusal (id expected : String) (passed : Bool) : Case :=
  { id, expected, outcome := if passed then expected else "other-error", passed }

private def cases : List Case := [
  result "zip229-prepared-v6-same-block-transparent" preparedUses,
  result "zip229-prepared-v6-multi-output-ordinal-parent" multiOutputOrdinalAndSuppliedParent,
  result "zip229-prepared-v6-context-vector-adversarial" adversarialContextVectors,
  result "zip229-prepared-v6-script-mutation" scriptMutationChangesDigest,
  result "zip229-prepared-v6-amount-mutation" amountMutationChangesDigest,
  result "zip229-prepared-v6-input-scriptsig-preservation" inputScriptMutationPreservesDigest,
  result "zip229-prepared-v6-v5-predecessor" v5PredecessorPrefix,
  result "zip229-prepared-v6-v6-predecessor" v6Predecessor,
  refusal "zip229-prepared-v6-forged-predecessor-identity" "prepared-predecessor-mismatch-1"
    forgedPredecessorIdentityRejected,
  refusal "zip229-prepared-v6-forged-predecessor-amount" "prepared-predecessor-mismatch-1"
    forgedPredecessorAmountRejected,
  refusal "zip229-prepared-v6-forged-predecessor-script" "prepared-predecessor-mismatch-1"
    forgedPredecessorScriptRejected,
  result "zip229-prepared-v6-later-policy" laterPolicyAccepted,
  refusal "zip229-prepared-v6-past-policy-era" "era" pastPolicyEraRejected,
  refusal "zip229-prepared-v6-preactivation-format" "prepared-preparation-transaction-version"
    preActivationFormatRejected,
  refusal "zip229-prepared-v6-wrong-branch" "prepared-transaction-version-and-explicit-branch" wrongBranchRejected,
  result "zip229-prepared-v6-sapling-spend" preparedUses,
  result "zip229-prepared-v6-sapling-binding-output-only" coinbaseSaplingBinding,
  result "zip229-prepared-v6-orchard-action" preparedUses,
  result "zip229-prepared-v6-orchard-binding" preparedUses,
  result "zip229-prepared-v6-ironwood-action" preparedUses,
  result "zip229-prepared-v6-ironwood-binding" preparedUses,
  result "zip229-prepared-v6-coinbase-sapling-binding" coinbaseSaplingBinding,
  result "zip229-prepared-v6-coinbase-ironwood-binding" coinbaseIronwoodBinding,
  refusal "zip229-prepared-v6-coinbase-orchard-refused" "disallowed-coinbase-use" noOrchardCoinbaseUse,
  refusal "zip229-prepared-v6-missing-authorization" "missing-authorization" missingAuthorizationRejected,
  refusal "zip229-prepared-v6-transparent-suffix-refused" "request-suffix" badSuffixRejected,
  result "zip229-prepared-v6-staged-plan-scopes" stagedPlanScopes,
  result "zip229-prepared-v6-staged-ideal" stagedIdealSuccess,
  refusal "zip229-prepared-v6-staged-late-no-exchange" "context-refusal-no-exchange"
    stagedLateFailureNoExchange
]

private def caseJson (entry : Case) : String :=
  "{\"id\":\"" ++ entry.id ++ "\",\"expected\":\"" ++ entry.expected ++ "\",\"outcome\":\"" ++
    entry.outcome ++ "\",\"passed\":" ++ (if entry.passed then "true}" else "false}")

private def reportJson : String :=
  "{\"cases\":[" ++ String.intercalate "," (cases.map caseJson) ++ "]}"

#eval IO.println ("ZIP229_PREPARED " ++ reportJson)
#eval IO.println ("ZIP229_PREPARED_USES " ++ indexedReportJson)

end Tests.Zip229Prepared
