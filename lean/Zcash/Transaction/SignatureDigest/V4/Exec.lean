module

public import Zcash.Transaction.SignatureDigest.V4.Spec
public import Zcash.Transaction.SignatureDigest.V3.Exec
public import Zcash.Transaction.V4.Exec

@[expose] public section

namespace Zcash.Transaction.SignatureDigest.V4

open Zcash.Encoding.Fields
open Zcash.Encoding.Words
open Zcash.Primitives.Blake2b256
open Zcash.Primitives.Blake2b256.Batch
open Zcash.Transaction.Transparent.Wire
open Zcash.Transaction.SignatureDigest.V3

/-- The final ZIP 243 personalization is the shared `ZcashSigHash` prefix
followed by the caller's unnormalized branch ID in LE32 order. -/
def finalPersonalization (branchId : UInt32) : Personalization :=
  Zcash.Transaction.SignatureDigest.V3.finalPersonalization branchId

def appendOutPoint (out : ByteArray) (point : Zcash.Types.OutPoint) : ByteArray :=
  Zcash.Transaction.SignatureDigest.V3.appendOutPoint out point

def prevoutsMessage (view : Zcash.Transaction.V4.View) : ByteArray :=
  view.inputs.foldl (fun out input => appendOutPoint out input.previousOutput) ByteArray.empty

def sequenceMessage (view : Zcash.Transaction.V4.View) : ByteArray :=
  view.inputs.foldl (fun out input => appendUInt32 out input.sequence) ByteArray.empty

def appendOutputView (out : ByteArray) (view : Zcash.Transaction.V4.View)
    (output : OutputView) : ByteArray :=
  appendVarBytes (appendI64 out output.value) (output.scriptPubKey.extract view.bytes)

def outputsMessage (view : Zcash.Transaction.V4.View) : ByteArray :=
  view.outputs.foldl (fun out output => appendOutputView out view output) ByteArray.empty

/-- Determine activation without serializing an all-like empty vector. -/
def outputsActive (view : Zcash.Transaction.V4.View) (context : Context) : Bool :=
  if isNone context.rawHashType then
    false
  else if isSingle context.rawHashType then
    match context.target with
    | .noTransparentInput => false
    | .transparent index _ _ => (view.outputs[index]?).isSome
  else
    true

def selectedOutputMessage (view : Zcash.Transaction.V4.View) (context : Context) :
    Option ByteArray :=
  if isNone context.rawHashType then
    none
  else if isSingle context.rawHashType then
    match context.target with
    | .noTransparentInput => none
    | .transparent index _ _ =>
      view.outputs[index]?.map (fun output => appendOutputView ByteArray.empty view output)
  else
    some (outputsMessage view)

/-- V4 JoinSplit descriptions are complete Groth16 records followed by the one
transaction-level public key; the adjacent signature is excluded. -/
def joinSplitsMessage (view : Zcash.Transaction.V4.View) : ByteArray :=
  let descriptions := view.joinSplits.foldl
    (fun out joinSplit => out.fastAppend (view.bytes.extract joinSplit.span.start joinSplit.span.stop))
    ByteArray.empty
  match view.authorization with
  | none => descriptions
  | some authorization => descriptions.fastAppend (authorization.publicKey.extract view.bytes)

/-- ZIP 243 retains every Spend byte through the Groth16 proof and excludes only
its trailing 64-byte `spendAuthSig`. -/
def saplingSpendsMessage (view : Zcash.Transaction.V4.View) : ByteArray :=
  view.spends.foldl (fun out spend => out.fastAppend
    (view.bytes.extract spend.span.start (spend.span.stop - Zcash.Pools.Sapling.WireV4.Spend.spendAuthSigBytes)))
    ByteArray.empty

/-- ZIP 243 hashes complete Sapling Output descriptions, including ciphertexts
and the Groth16 proof. -/
def saplingOutputsMessage (view : Zcash.Transaction.V4.View) : ByteArray :=
  view.saplingOutputs.foldl (fun out output => out.fastAppend
    (view.bytes.extract output.span.start output.span.stop)) ByteArray.empty

def appendRawHashType (out : ByteArray) (rawHashType : UInt32) : ByteArray :=
  appendUInt32 out rawHashType

/-- Fixed final fields through the full raw sighash word. -/
def finalPrefix (view : Zcash.Transaction.V4.View) (context : Context)
    (prevouts sequences outputs joinSplits saplingSpends saplingOutputs : Digest) : ByteArray :=
  let out := appendLE ByteArray.empty 4 view.version.original.toNat
  let out := appendUInt32 out view.groupId
  let out := out.fastAppend prevouts.val
  let out := out.fastAppend sequences.val
  let out := out.fastAppend outputs.val
  let out := out.fastAppend joinSplits.val
  let out := out.fastAppend saplingSpends.val
  let out := out.fastAppend saplingOutputs.val
  let out := appendUInt32 out view.lockTime
  let out := appendUInt32 out view.expiryHeight
  let out := appendI64 out view.saplingBalance
  appendRawHashType out context.rawHashType

/-- Assemble the sole final preimage. Missing input targets are refused rather
than becoming a no-input target. -/
def finalMessage (view : Zcash.Transaction.V4.View) (context : Context)
    (prevouts sequences outputs joinSplits saplingSpends saplingOutputs : Digest) : Option ByteArray :=
  let out := finalPrefix view context prevouts sequences outputs joinSplits saplingSpends saplingOutputs
  match context.target with
  | .noTransparentInput => some out
  | .transparent index scriptCode amount =>
    match view.inputs[index]? with
    | none => none
    | some input =>
      let out := appendOutPoint out input.previousOutput
      let out := appendVarBytes out scriptCode
      let out := appendI64 out amount
      some (appendUInt32 out input.sequence)

def componentMessages (view : Zcash.Transaction.V4.View) (context : Context) :
    List (Stage × Personalization × ByteArray) :=
  let prevouts := if anyoneCanPay context.rawHashType then []
    else [(.prevouts, prevoutsPersonalization, prevoutsMessage view)]
  let sequences :=
    if anyoneCanPay context.rawHashType || isNone context.rawHashType || isSingle context.rawHashType
    then [] else [(.sequence, sequencePersonalization, sequenceMessage view)]
  let outputs := if outputsActive view context then
    match selectedOutputMessage view context with
    | none => []
    | some message => [(.outputs, outputsPersonalization, message)]
  else []
  let joinSplits := if view.joinSplits.isEmpty then []
    else [(.joinSplits, joinSplitsPersonalization, joinSplitsMessage view)]
  let spends := if view.spends.isEmpty then []
    else [(.saplingSpends, saplingSpendsPersonalization, saplingSpendsMessage view)]
  let saplingOutputs := if view.saplingOutputs.isEmpty then []
    else [(.saplingOutputs, saplingOutputsPersonalization, saplingOutputsMessage view)]
  prevouts ++ sequences ++ outputs ++ joinSplits ++ spends ++ saplingOutputs

def takeComponent (enabled : Bool) (remaining : List Digest) : Option (Digest × List Digest) :=
  if enabled then
    match remaining with
    | [] => none
    | digest :: remaining => some (digest, remaining)
  else
    some (zero, remaining)

/-- Map active replies into the six fixed final slots, supplying literal zeroes
only for disabled slots and rejecting every cardinality mismatch. -/
def assembleFinalMessage (view : Zcash.Transaction.V4.View) (context : Context)
    (digests : List Digest) : Option ByteArray := do
  let (prevouts, remaining) ← takeComponent (!anyoneCanPay context.rawHashType) digests
  let (sequences, remaining) ← takeComponent
    (!(anyoneCanPay context.rawHashType || isNone context.rawHashType || isSingle context.rawHashType))
    remaining
  let (outputs, remaining) ← takeComponent (outputsActive view context) remaining
  let (joinSplits, remaining) ← takeComponent (!view.joinSplits.isEmpty) remaining
  let (spends, remaining) ← takeComponent (!view.spends.isEmpty) remaining
  let (saplingOutputs, remaining) ← takeComponent (!view.saplingOutputs.isEmpty) remaining
  if remaining.isEmpty then
    finalMessage view context prevouts sequences outputs joinSplits spends saplingOutputs
  else
    none

def checkTarget (view : Zcash.Transaction.V4.View) (context : Context) : Except Error Unit :=
  match context.target with
  | .noTransparentInput => .ok ()
  | .transparent index scriptCode amount =>
    match view.inputs[index]? with
    | none => .error .inputIndex
    | some _ =>
      if _ : scriptCode.size ≤ maxCompactSize64 then
        if _ : I64InRange amount then .ok () else .error .amountRange
      else
        .error .scriptLength

def checkJoinSplitAuthorization (view : Zcash.Transaction.V4.View) : Except Error Unit :=
  if view.joinSplits.isEmpty then
    .ok ()
  else
    match view.authorization with
    | none => .error .missingAuthorization
    | some _ => .ok ()

/-- Validate only raw context representability and the source-required JoinSplit
key, then construct the active component plan. -/
def plan (view : Zcash.Transaction.V4.View) (context : Context) : Except Error Plan := do
  checkTarget view context
  checkJoinSplitAuthorization view
  pure {
    componentMessages := componentMessages view context
    finalMessage := assembleFinalMessage view context
    finalPerson := finalPersonalization context.branchId }

/-- Direct pure evaluation of exactly the active components followed by one
final request; a failure cannot manufacture a zero digest. -/
def digest (hash : Interpretation) (view : Zcash.Transaction.V4.View) (context : Context) :
    Except Error Digest := do
  let planned ← plan view context
  let components := planned.componentMessages.map
    (fun component => hash component.2.1 component.2.2)
  match planned.finalMessage components with
  | none => throw .missingAuthorization
  | some message => pure (hash planned.finalPerson message)

/-- Decode one exact V4 interval before constructing its ZIP 243 digest. -/
def decodeExact (hash : Interpretation) (cursor : Cursor) (context : Context) :
    Except Error (Digest × Zcash.Transaction.V4.View) := do
  let view ← (Zcash.Transaction.V4.decodeExact cursor).mapError Error.wire
  let result ← digest hash view context
  pure (result, view)

end Zcash.Transaction.SignatureDigest.V4
