module
import all Init.Data.String.Defs

import Tests.HistoricalGenesisFixtures
import Zcash.Transaction.AuthorizationCommitment.V5.Exec
import Zcash.Transaction.Digest.V5.EffectsExec
import Zcash.Transaction.Identity.V5.Exec
import Zcash.Transaction.SignatureDigest.V5.Exec
import Zcash.Validation.Historical.V5SignatureDigestExec
meta import Tests.HistoricalGenesisFixtures
meta import Zcash.Transaction.AuthorizationCommitment.V5.Exec
meta import Zcash.Transaction.Digest.V5.EffectsExec
meta import Zcash.Transaction.Identity.V5.Exec
meta import Zcash.Transaction.SignatureDigest.V5.Exec
meta import Zcash.Validation.Historical.V5SignatureDigestExec

namespace Tests.Zip244Coupled

open Zcash.Encoding.Fields
open Zcash.Primitives.Blake2b256
open Zcash.Transaction.Digest.V5
open Zcash.Transaction.SignatureDigest.V5
open Zcash.Validation.Historical
open Zcash.Validation.Historical.V5SignatureDigest
open Zcash.Upgrades.Historical
open Tests.HistoricalGenesisFixtures

private def fill (size : Nat) (byte : UInt8) : ByteArray :=
  ⟨Array.replicate size byte⟩

private def common : ByteArray :=
  ⟨#[5, 0, 0, 0x80, 0x0a, 0x27, 0xa7, 0x26, 0xb4, 0xd0, 0xd6, 0xc2,
     0x21, 0x43, 0x65, 0x87, 0x78, 0x56, 0x34, 0x12]⟩

private def p2shOuter : ByteArray := ⟨#[0xa9, 0x14]⟩ ++ fill 20 0x91 ++ ⟨#[0x87]⟩
private def redeemScript : ByteArray := ⟨#[0x51, 0x21, 0x52]⟩

private def inputOne : ByteArray :=
  fill 32 0x11 ++ ⟨#[1, 0, 0, 0, 2, 0x51, 0x52, 0x44, 0x33, 0x22, 0x11]⟩

private def inputTwo : ByteArray :=
  fill 32 0x12 ++ ⟨#[2, 0, 0, 0, 1, 0x53, 0x88, 0x77, 0x66, 0x55]⟩

private def outputOne : ByteArray :=
  ⟨#[1, 0, 0, 0, 0, 0, 0, 0, 23]⟩ ++ p2shOuter

private def outputTwo : ByteArray :=
  ⟨#[2, 0, 0, 0, 0, 0, 0, 0, 2, 0x51, 0x21]⟩

private def saplingSpend (cv nullifier rk : UInt8) : ByteArray :=
  fill 32 cv ++ fill 32 nullifier ++ fill 32 rk

private def saplingCiphertext : ByteArray :=
  fill 52 0x61 ++ fill 512 0x62 ++ fill 16 0x63

private def saplingOutput : ByteArray :=
  fill 32 0x44 ++ fill 32 0x45 ++ fill 32 0x46 ++ saplingCiphertext ++ fill 80 0x48

/-- Two distinct spends and P0/P1/S0/S1 authorization fields distinguish
per-spend interleaving from the required category grouping. -/
private def saplingBytes : ByteArray :=
  ⟨#[2]⟩ ++ saplingSpend 0x21 0x22 0x23 ++ saplingSpend 0x31 0x32 0x33 ++
    ⟨#[1]⟩ ++ saplingOutput ++ ⟨#[0x10, 0, 0, 0, 0, 0, 0, 0]⟩ ++ fill 32 0x81 ++
    fill 192 0xa0 ++ fill 192 0xa1 ++ fill 64 0xb0 ++ fill 64 0xb1 ++
    fill 192 0xc0 ++ fill 64 0xd0

private def orchardAction (cv nullifier rk cmx ephemeral : UInt8) : ByteArray :=
  fill 32 cv ++ fill 32 nullifier ++ fill 32 rk ++ fill 32 cmx ++ fill 32 ephemeral ++
    fill 52 0x71 ++ fill 512 0x72 ++ fill 16 0x73 ++ fill 80 0x74

private def orchardBytes : ByteArray :=
  ⟨#[2]⟩ ++ orchardAction 0x41 0x42 0x43 0x44 0x45 ++ orchardAction 0x51 0x52 0x53 0x54 0x55 ++
    ⟨#[1, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff]⟩ ++ fill 32 0x75 ++
    ⟨#[3, 0xd1, 0xd2, 0xd3]⟩ ++ fill 64 0xe0 ++ fill 64 0xe1 ++ fill 64 0xf0

private def source (outputs : ByteArray) : ByteArray :=
  common ++ ⟨#[2]⟩ ++ inputOne ++ inputTwo ++ outputs ++ saplingBytes ++ orchardBytes

private def richSource : ByteArray := source (⟨#[2]⟩ ++ outputOne ++ outputTwo)
private def singleMissingSource : ByteArray := source (⟨#[1]⟩ ++ outputOne)
private def emptySource : ByteArray := common ++ ⟨#[0, 0, 0, 0, 0]⟩

private def read (bytes : ByteArray) : Except Zcash.Transaction.V5.Error Zcash.Transaction.V5.View :=
  Zcash.Transaction.V5.decodeExact ⟨bytes, 0, bytes.size⟩

private def sourceLiteral : Bool :=
  match read richSource with
  | .error _ => false
  | .ok view =>
      view.span.stop == richSource.size && view.inputs.length == 2 && view.outputs.length == 2 &&
        view.sapling.spends.length == 2 && view.sapling.outputs.length == 1 &&
          view.orchard.actions.length == 2 && view.branchId == 0xc2d6d0b4

#guard sourceLiteral

private def emptyEffectLiteral : Bool :=
  match read emptySource with
  | .error _ => false
  | .ok view =>
      match transparentNode view with
      | .hash .v5Transparent _ leading [] suffix => leading.isEmpty && suffix.isEmpty
      | _ => false

#guard emptyEffectLiteral


/-- This interpretation makes the transparent empty child observable in the
TxID root preimage; a constant-zero interpretation would not. -/
private def distinguishingTag (message : ByteArray) : UInt8 :=
  if message.isEmpty then 0x11 else if (message[32]?.getD 0) == 0 then 0x22 else 0x33

private def distinguishingHash : Interpretation := fun _ message =>
  ⟨⟨Array.replicate 32 (distinguishingTag message)⟩, by simp [ByteArray.size]⟩

/-- The absent transparent component is its personalized empty hash, consumed
as the second TxID child, rather than a pre-V5 literal-zero digest. -/
private def transparentZeroDigestChildLiteral : Bool :=
  match read emptySource with
  | .error _ => false
  | .ok view =>
      let header := Node.eval distinguishingHash (headerNode view)
      let transparent := Node.eval distinguishingHash (transparentNode view)
      let sapling := Node.eval distinguishingHash (saplingNode view)
      let orchard := Node.eval distinguishingHash (orchardNode view)
      let canonical := message ByteArray.empty [header, transparent, sapling, orchard] ByteArray.empty
      let zeroed := message ByteArray.empty [header, zero, sapling, orchard] ByteArray.empty
      let root := branchDomain "ZcashTxHash_" view.branchId
      transparent != zero && canonical != zeroed &&
        distinguishingHash root canonical != distinguishingHash root zeroed &&
          (Zcash.Transaction.Identity.V5.digest distinguishingHash view).raw ==
            distinguishingHash root canonical

#guard transparentZeroDigestChildLiteral

private def saplingNoncompact : ByteArray :=
  fill 32 0x21 ++ fill 32 0x81 ++ fill 32 0x23 ++
    fill 32 0x31 ++ fill 32 0x81 ++ fill 32 0x33

private def saplingCompact : ByteArray :=
  fill 32 0x45 ++ fill 32 0x46 ++ fill 52 0x61

private def saplingMemo : ByteArray := fill 512 0x62
private def saplingOutputNoncompact : ByteArray := fill 32 0x44 ++ fill 16 0x63 ++ fill 80 0x48

private def orchardCompact : ByteArray :=
  fill 32 0x42 ++ fill 32 0x44 ++ fill 32 0x45 ++ fill 52 0x71 ++
    fill 32 0x52 ++ fill 32 0x54 ++ fill 32 0x55 ++ fill 52 0x71

private def orchardMemo : ByteArray := fill 512 0x72 ++ fill 512 0x72

private def orchardNoncompact : ByteArray :=
  fill 32 0x41 ++ fill 32 0x43 ++ fill 16 0x73 ++ fill 80 0x74 ++
    fill 32 0x51 ++ fill 32 0x53 ++ fill 16 0x73 ++ fill 80 0x74

private def saplingEffectLiteral : Bool :=
  match read richSource with
  | .error _ => false
  | .ok view =>
      match saplingNode view, orchardNode view with
      | .hash .v5Sapling _ _ [
          .hash .v5SaplingSpends _ _ [
            .hash .v5SaplingSpendCompact _ _ [] _,
            .hash .v5SaplingSpendNoncompact _ noncompact [] _] _,
          .hash .v5SaplingOutputs _ _ [
            .hash .v5SaplingOutputCompact _ compact [] _,
            .hash .v5SaplingOutputMemos _ memos [] _,
            .hash .v5SaplingOutputNoncompact _ outputNoncompact [] _] _] _,
        .hash .v5Orchard _ _ [
          .hash .v5OrchardCompact _ compactAction [] _,
          .hash .v5OrchardMemos _ memoAction [] _,
          .hash .v5OrchardNoncompact _ noncompactAction [] _] _ =>
          noncompact == saplingNoncompact && compact == saplingCompact && memos == saplingMemo &&
            outputNoncompact == saplingOutputNoncompact && compactAction == orchardCompact &&
              memoAction == orchardMemo && noncompactAction == orchardNoncompact
      | _, _ => false

#guard saplingEffectLiteral

private def authorizationTreeShape : Bool :=
  match read richSource with
  | .error _ => false
  | .ok view =>
      match Zcash.Transaction.AuthorizationCommitment.V5.tree view with
      | .hash .v5Auth _ _ [
          .hash .v5AuthTransparent _ _ [] _,
          .hash .v5AuthSapling _ _ [] _,
          .hash .v5AuthOrchard _ _ [] _] _ => true
      | _ => false

#guard authorizationTreeShape

private def saplingAuthorization : ByteArray :=
  fill 192 0xa0 ++ fill 192 0xa1 ++ fill 64 0xb0 ++ fill 64 0xb1 ++ fill 192 0xc0 ++ fill 64 0xd0

private def transparentAuthorization : ByteArray := ⟨#[2, 0x51, 0x52, 1, 0x53]⟩
private def orchardAuthorization : ByteArray := ⟨#[0xd1, 0xd2, 0xd3]⟩ ++ fill 64 0xe0 ++ fill 64 0xe1 ++ fill 64 0xf0

private def authorizationFieldsLiteral : Bool :=
  match read richSource with
  | .error _ => false
  | .ok view =>
      Zcash.Transaction.Digest.V5.Fields.transparentScriptsMessage view == transparentAuthorization &&
        Zcash.Transaction.Digest.V5.Fields.saplingAuthorizationMessage view == saplingAuthorization &&
          Zcash.Transaction.Digest.V5.Fields.orchardAuthorizationMessage view == orchardAuthorization

#guard authorizationFieldsLiteral


/-- The source's two distinct spends use ZIP 244's grouped P0/P1/S0/S1
authorization preimage, not P0/S0/P1/S1 records. -/
private def saplingAuthorizationGroupingLiteral : Bool :=
  match read richSource with
  | .error _ => false
  | .ok view =>
      Zcash.Transaction.Digest.V5.Fields.saplingAuthorizationFields view == [
        fill 192 0xa0, fill 192 0xa1, fill 64 0xb0, fill 64 0xb1,
        fill 192 0xc0, fill 64 0xd0]

#guard saplingAuthorizationGroupingLiteral

private def resolvedOutputs : List Zcash.Validation.Historical.Output := [
  { value := 1, scriptPubKey := p2shOuter },
  { value := 2, scriptPubKey := redeemScript }]

private def previousOutputs : List SpentOutput := spentOutputs resolvedOutputs

private def amountMessage : ByteArray :=
  ⟨#[1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0]⟩

private def scriptMessage : ByteArray := ⟨#[23]⟩ ++ p2shOuter ++ ⟨#[3]⟩ ++ redeemScript
private def sequenceMessage : ByteArray := ⟨#[0x44, 0x33, 0x22, 0x11, 0x88, 0x77, 0x66, 0x55]⟩

private def hasSignatureComponents (hashType : Int) (view : Zcash.Transaction.V5.View) : Bool :=
  match tree view { target := .transparent 1 hashType, previousOutputs } with
  | .error _ => false
  | .ok (.hash .v5Signature _ _ [_,
      .hash .v5TransparentSignature _ leading [_,
        .hash .v5Amounts _ amounts [] _,
        .hash .v5ScriptPubKeys _ scripts [] _,
        .hash .v5Sequence _ sequences [] _, _, _] _, _, _] _) =>
      leading == ⟨#[UInt8.ofNat hashType.toNat]⟩ && amounts == amountMessage &&
        scripts == scriptMessage && sequences == sequenceMessage
  | .ok _ => false

private def signatureNoneLiteral : Bool :=
  match read richSource with
  | .error _ => false
  | .ok view => hasSignatureComponents 0x02 view

#guard signatureNoneLiteral

private def signatureSingleLiteral : Bool :=
  match read richSource with
  | .error _ => false
  | .ok view => hasSignatureComponents 0x03 view

#guard signatureSingleLiteral

private def checkedHashTypeLiteral : Bool :=
  match read richSource with
  | .error _ => false
  | .ok view =>
      match checkContext view { target := .transparent 1 0x04, previousOutputs } with
      | .error .hashType => true
      | _ => false

#guard checkedHashTypeLiteral

private def missingSingleLiteral : Bool :=
  match read singleMissingSource with
  | .error _ => false
  | .ok view =>
      match checkContext view { target := .transparent 1 0x03, previousOutputs } with
      | .error .singleOutput => true
      | _ => false

#guard missingSingleLiteral


/-- Raw previous-output values are signed i64 wire words, independently of
monetary admission in the production observer. -/
private def signedOutput (value : Int) : SpentOutput :=
  { value, scriptPubKey := ByteArray.empty }

private def signedOutputs (unselected selected : Int) : List SpentOutput :=
  [signedOutput unselected, signedOutput selected]

private def signedContext (hashType unselected selected : Int) : Context :=
  { target := .transparent 1 hashType, previousOutputs := signedOutputs unselected selected }

private def signedAggregateMessage : ByteArray :=
  ⟨#[0, 0, 0, 0, 0, 0, 0, 0x80]⟩ ++
    ⟨#[0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x7f]⟩ ++
      fill 8 0xff ++ fill 8 0 ++ ⟨#[1, 0, 0, 0, 0, 0, 0, 0]⟩

private def signedSelectedMessage : ByteArray :=
  fill 32 0x12 ++ ⟨#[2, 0, 0, 0]⟩ ++ fill 8 0xff ++
    ⟨#[0, 0x88, 0x77, 0x66, 0x55]⟩

/-- Exact two's-complement i64 aggregate and selected-input encodings. -/
private def signedPreviousOutputEncodingLiteral : Bool :=
  amountsMessage [signedOutput minI64, signedOutput maxI64, signedOutput (-1),
    signedOutput 0, signedOutput 1] == signedAggregateMessage &&
    match read richSource with
    | .error _ => false
    | .ok view =>
        selectedInputMessage view (signedContext 1 41 (-1)) 1 == some signedSelectedMessage

#guard signedPreviousOutputEncodingLiteral

private def acceptsSignedPreviousOutput (value : Int) : Bool :=
  match checkPreviousOutputs (signedOutputs 41 value) with
  | .ok () => true
  | .error _ => false

private def refusesSignedPreviousOutput (value : Int) : Bool :=
  match checkPreviousOutputs (signedOutputs 41 value) with
  | .error .previousOutputValue => true
  | _ => false

/-- Both signed endpoints are representable; the complete ACP vector is still
checked before its unselected aggregate leaves are made empty. -/
private def signedPreviousOutputRangeLiteral : Bool :=
  acceptsSignedPreviousOutput minI64 && acceptsSignedPreviousOutput maxI64 &&
    acceptsSignedPreviousOutput (-1) && acceptsSignedPreviousOutput 0 &&
      acceptsSignedPreviousOutput 1 && refusesSignedPreviousOutput (minI64 - 1) &&
        refusesSignedPreviousOutput (maxI64 + 1) &&
          match read richSource with
          | .error _ => false
          | .ok view =>
              match checkContext view (signedContext 0x81 (minI64 - 1) 1) with
              | .error .previousOutputValue => true
              | _ => false

#guard signedPreviousOutputRangeLiteral

private def branchPrepared : Prepared :=
  { block := controlBlock
    before := controlState
    era := .nu6
    candidateUtxos := controlState.utxos
    candidateSproutNullifiers := controlState.sprout.nullifiers
    candidateSaplingNullifiers := controlState.sapling.nullifiers
    scriptContexts := []
    feeTotal := 0
    deferredNetChange := 0
    sproutDelta := 0
    saplingDelta := 0
    transparentDelta := 0
    sproutCommitments := 0
    saplingCommitments := 0
    jobs := []
    candidateOrchardNullifiers := controlState.orchard.nullifiers
    orchardDelta := 0
    orchardCommitments := 0
    candidateIronwoodNullifiers := controlState.ironwood.nullifiers
    ironwoodDelta := 0
    ironwoodCommitments := 0 }

private def historicalBranchLiteral : Bool :=
  match read richSource with
  | .error _ => false
  | .ok view => !v5BranchAgrees view branchPrepared

#guard historicalBranchLiteral

private def requestOccurrenceLiteral : Bool :=
  let request : TransparentRequest :=
    { inputIndex := 1, signature := ⟨#[0xaa]⟩, hashType := 0x02, hashTypeByte := 0x02,
      signatureWithHashType := ⟨#[0xaa, 0x02]⟩ }
  let context := transparentContext request resolvedOutputs
  match context.target with
  | .transparent index hashType =>
      index == request.inputIndex && hashType == request.hashType &&
        context.previousOutputs == previousOutputs
  | .shielded => false

#guard requestOccurrenceLiteral

end Tests.Zip244Coupled
