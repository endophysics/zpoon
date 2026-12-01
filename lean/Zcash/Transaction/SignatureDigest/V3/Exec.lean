import Zcash.Transaction.SignatureDigest.V3.Spec
import Zcash.Transaction.V3.Exec

namespace Zcash.Transaction.SignatureDigest.V3

open Zcash.Encoding.Fields
open Zcash.Encoding.Words
open Zcash.Primitives.Blake2b256
open Zcash.Primitives.Blake2b256.Batch
open Zcash.Transaction.Transparent.Wire

/-- Efficient executor-side construction of the final personalization. Its
separate source relation is `FinalPersonalization`. -/
def finalPersonalization (branchId : UInt32) : Personalization :=
  ⟨ByteArray.push
      (ByteArray.push
        (ByteArray.push
          (ByteArray.push sigHashPrefix (UInt8.ofNat branchId.toNat))
          (UInt8.ofNat (branchId.toNat / 256)))
        (UInt8.ofNat (branchId.toNat / 65_536)))
      (UInt8.ofNat (branchId.toNat / 16_777_216)), by
    simp [sigHashPrefix, ascii]⟩

def appendOutPoint (out : ByteArray) (point : Zcash.Types.OutPoint) : ByteArray :=
  appendUInt32 (point.hash.appendWireBytes out) point.index

def prevoutsMessage (view : Zcash.Transaction.V3.View) : ByteArray :=
  view.inputs.foldl (fun out input => appendOutPoint out input.previousOutput) ByteArray.empty

def sequenceMessage (view : Zcash.Transaction.V3.View) : ByteArray :=
  view.inputs.foldl (fun out input => appendUInt32 out input.sequence) ByteArray.empty

def appendOutputView (out : ByteArray) (view : Zcash.Transaction.V3.View)
    (output : OutputView) : ByteArray :=
  appendVarBytes (appendI64 out output.value) (output.scriptPubKey.extract view.bytes)

def outputsMessage (view : Zcash.Transaction.V3.View) : ByteArray :=
  view.outputs.foldl (fun out output => appendOutputView out view output) ByteArray.empty

/-- Cheaply determine whether hashOutputs is active.  In particular, all-like
empty output vectors are active without first constructing their message. -/
def outputsActive (view : Zcash.Transaction.V3.View) (context : Context) : Bool :=
  if isNone context.rawHashType then
    false
  else if isSingle context.rawHashType then
    match context.target with
    | .noTransparentInput => false
    | .transparent index _ _ => (view.outputs[index]?).isSome
  else
    true

/-- Construct a hashOutputs payload only when `outputsActive` selected it. -/
def selectedOutputMessage (view : Zcash.Transaction.V3.View) (context : Context) :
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

def joinSplitsMessage (view : Zcash.Transaction.V3.View) : ByteArray :=
  let descriptions := view.joinSplits.foldl
    (fun out joinSplit => out.fastAppend (view.bytes.extract joinSplit.span.start joinSplit.span.stop))
    ByteArray.empty
  match view.authorization with
  | none => descriptions
  | some authorization => descriptions.fastAppend (authorization.publicKey.extract view.bytes)

/-- Preserve the complete raw hash-type word as one four-byte LE final field;
selection masks never normalize this committed field. -/
def appendRawHashType (out : ByteArray) (rawHashType : UInt32) : ByteArray :=
  appendUInt32 out rawHashType

/-- The fixed final-message fields through the complete raw hash-type word. -/
def finalPrefix (view : Zcash.Transaction.V3.View) (context : Context)
    (prevouts sequences outputs joinSplits : Digest) : ByteArray :=
  let out := appendLE ByteArray.empty 4 view.version.original.toNat
  let out := appendUInt32 out view.groupId
  let out := out.fastAppend prevouts.val
  let out := out.fastAppend sequences.val
  let out := out.fastAppend outputs.val
  let out := out.fastAppend joinSplits.val
  let out := appendUInt32 out view.lockTime
  let out := appendUInt32 out view.expiryHeight
  appendRawHashType out context.rawHashType

/-- Efficient ordered final serializer. Its independent field relation is
`FinalMessage`. -/
def finalMessage (view : Zcash.Transaction.V3.View) (context : Context)
    (prevouts sequences outputs joinSplits : Digest) : Option ByteArray :=
  let out := finalPrefix view context prevouts sequences outputs joinSplits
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

/-- The staged primitive work required for one ZIP 143 digest. Components are
listed only when enabled, in ZIP order; `finalMessage` inserts literal zeros
only for disabled components and rejects any wrong component cardinality. -/
structure Plan where
  componentMessages : List (Stage × Personalization × ByteArray)
  finalMessage : List Digest → Option ByteArray
  finalPerson : Personalization
def componentMessages (view : Zcash.Transaction.V3.View) (context : Context) :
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
  prevouts ++ sequences ++ outputs ++ joinSplits

def takeComponent (enabled : Bool) (remaining : List Digest) :
    Option (Digest × List Digest) :=
  if enabled then
    match remaining with
    | [] => none
    | digest :: remaining => some (digest, remaining)
  else
    some (zero, remaining)

/-- Insert the four component positions in final-message order.  There is no
value substituted for a missing enabled reply and no silent acceptance of a
surplus reply. -/
def assembleFinalMessage (view : Zcash.Transaction.V3.View) (context : Context)
    (digests : List Digest) : Option ByteArray := do
  let (prevouts, remaining) ← takeComponent (!anyoneCanPay context.rawHashType) digests
  let (sequences, remaining) ← takeComponent
    (!(anyoneCanPay context.rawHashType || isNone context.rawHashType || isSingle context.rawHashType))
    remaining
  let (outputs, remaining) ← takeComponent (outputsActive view context) remaining
  let (joinSplits, remaining) ← takeComponent (!view.joinSplits.isEmpty) remaining
  if remaining.isEmpty then
    finalMessage view context prevouts sequences outputs joinSplits
  else
    none

def checkTarget (view : Zcash.Transaction.V3.View) (context : Context) : Except Error Unit :=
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

def checkJoinSplitAuthorization (view : Zcash.Transaction.V3.View) : Except Error Unit :=
  if view.joinSplits.isEmpty then
    .ok ()
  else
    match view.authorization with
    | none => .error .missingAuthorization
    | some _ => .ok ()

/-- Validate only context representability and the source-view's required
JoinSplit public key, then construct the canonical component plan.  This does
not run a hash primitive or infer any spending/script authorization. -/
def plan (view : Zcash.Transaction.V3.View) (context : Context) : Except Error Plan := do
  checkTarget view context
  checkJoinSplitAuthorization view
  pure {
    componentMessages := componentMessages view context
    finalMessage := assembleFinalMessage view context
    finalPerson := finalPersonalization context.branchId }

/-- Evaluate exactly the plan's active personalized component messages followed
by its final message.  The `none` branch is unreachable for a plan constructed
by `plan` and its own mapped component list; it never manufactures a digest. -/
def digest (hash : Interpretation) (view : Zcash.Transaction.V3.View) (context : Context) :
    Except Error Digest := do
  let planned ← plan view context
  let components := planned.componentMessages.map
    (fun component => hash component.2.1 component.2.2)
  match planned.finalMessage components with
  | none => throw .missingAuthorization
  | some message => pure (hash planned.finalPerson message)

/-- Decode one exact V3 source interval before planning the raw ZIP 143 digest.
A caller that constructs an arbitrary `V3.View` cannot obtain this original
byte framing claim through the view-based helper. -/
def decodeExact (hash : Interpretation) (cursor : Cursor) (context : Context) :
    Except Error (Digest × Zcash.Transaction.V3.View) := do
  let view ← (Zcash.Transaction.V3.decodeExact cursor).mapError Error.wire
  let result ← digest hash view context
  pure (result, view)

end Zcash.Transaction.SignatureDigest.V3
