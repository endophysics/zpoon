module
import all Init.Data.String.Defs

public import Zcash.Transaction.SignatureDigest.V5.Spec
public import Zcash.Transaction.Digest.V5.EffectsExec
public import Zcash.Transaction.V5.Exec

@[expose] public section

namespace Zcash.Transaction.SignatureDigest.V5

open Zcash.Encoding.Fields
open Zcash.Encoding.Words
open Zcash.Primitives.Blake2b256
open Zcash.Transaction.Digest.V5
open Zcash.Types


/-- Serialize one outpoint in its original field order. -/
def appendOutPoint (out : ByteArray) (point : OutPoint) : ByteArray :=
  appendUInt32 (point.hash.appendWireBytes out) point.index

/-- The external integer is narrowed only after `checkHashType` has established
that it is one of the six legal one-byte encodings. -/
def hashTypeByte (hashType : Int) : UInt8 := UInt8.ofNat hashType.toNat

def hashTypePrefix (hashType : Int) : ByteArray :=
  ByteArray.empty.push (hashTypeByte hashType)

def anyoneCanPay (hashType : Int) : Bool :=
  decide (AnyoneCanPay hashType)

def noneMode (hashType : Int) : Bool :=
  decide (NoneMode hashType)

def singleMode (hashType : Int) : Bool :=
  decide (SingleMode hashType)

/-- Concatenate signed raw value words in the supplied, input-aligned order. -/
def amountsMessage (outputs : List SpentOutput) : ByteArray :=
  outputs.foldl (fun out output => appendI64 out output.value) ByteArray.empty

/-- Concatenate each supplied outer `scriptPubKey` with canonical CompactSize
framing. -/
def scriptPubKeysMessage (outputs : List SpentOutput) : ByteArray :=
  varBytesVector outputs (·.scriptPubKey)

/-- Build the selected input message from one original input and exactly the
same ordinal of the declared resolved-output vector. -/
def selectedInputMessage (view : Zcash.Transaction.V5.View) (context : Context)
    (index : Nat) : Option ByteArray :=
  match view.inputs[index]?, context.previousOutputs[index]? with
  | some input, some output =>
      let out := appendOutPoint
        (ByteArray.emptyWithCapacity (48 + varBytesWidth output.scriptPubKey.size)) input.previousOutput
      let out := appendI64 out output.value
      let out := appendVarBytes out output.scriptPubKey
      some (appendUInt32 out input.sequence)
  | _, _ => none

/-- Reject an unrepresentable external tag before it can reach `UInt8.ofNat`. -/
def checkHashType (hashType : Int) : Except Error Unit :=
  if _ : LegalHashType hashType then .ok () else .error .hashType

/-- Check every supplied resolved output, including entries not committed by an
ANYONECANPAY aggregate.  This preserves the complete-vector API invariant. -/
def checkPreviousOutputs : List SpentOutput → Except Error Unit
  | [] => .ok ()
  | output :: outputs =>
      if _ : I64InRange output.value then
        if _ : output.scriptPubKey.size ≤ maxCompactSize64 then
          checkPreviousOutputs outputs
        else
          .error .scriptLength
      else
        .error .previousOutputValue

def checkOrdinaryContext (view : Zcash.Transaction.V5.View) (context : Context) : Except Error Unit :=
  if context.previousOutputs.length = view.inputs.length then
    checkPreviousOutputs context.previousOutputs
  else
    .error .contextLength

/-- Validate only the explicit raw signing context.  No script execution,
monetary admission, or UTXO provenance is implied by success. -/
def checkContext (view : Zcash.Transaction.V5.View) (context : Context) : Except Error Unit :=
  match context.target with
  | .shielded =>
      if isCoinbase view then
        if context.previousOutputs.isEmpty then .ok () else .error .contextLength
      else
        checkOrdinaryContext view context
  | .transparent index hashType =>
      if isCoinbase view || view.inputs.isEmpty then
        .error .coinbaseTarget
      else if index < view.inputs.length then
        do
          checkHashType hashType
          checkOrdinaryContext view context
          if SingleMode hashType then
            if index < view.outputs.length then .ok () else .error .singleOutput
          else
            .ok ()
      else
        .error .inputIndex

/-- The personalized empty leaf is distinct from a disabled pre-V5 zero digest. -/
def emptyNode (stage : Zcash.Primitives.Blake2b256.Batch.Stage)
    (person : Personalization) : Node :=
  Node.leaf stage person ByteArray.empty

def prevoutsSignatureNode (view : Zcash.Transaction.V5.View) (hashType : Int) : Node :=
  if AnyoneCanPay hashType then
    emptyNode .v5Prevouts (domain "ZTxIdPrevoutHash")
  else
    prevoutsNode view.inputs

def amountsSignatureNode (context : Context) (hashType : Int) : Node :=
  Node.leaf .v5Amounts (domain "ZTxTrAmountsHash")
    (if AnyoneCanPay hashType then ByteArray.empty else amountsMessage context.previousOutputs)

def scriptsSignatureNode (context : Context) (hashType : Int) : Node :=
  Node.leaf .v5ScriptPubKeys (domain "ZTxTrScriptsHash")
    (if AnyoneCanPay hashType then ByteArray.empty else scriptPubKeysMessage context.previousOutputs)

/-- ZIP 244 retains aggregate sequences for NONE and SINGLE; only
ANYONECANPAY selects the personalized empty sequence leaf. -/
def sequencesSignatureNode (view : Zcash.Transaction.V5.View) (hashType : Int) : Node :=
  if anyoneCanPay hashType then
    emptyNode .v5Sequence (domain "ZTxIdSequencHash")
  else
    sequenceNode view.inputs

def outputsSignatureNode (view : Zcash.Transaction.V5.View) (index : Nat)
    (hashType : Int) : Node :=
  if NoneMode hashType then
    emptyNode .v5Outputs (domain "ZTxIdOutputsHash")
  else if SingleMode hashType then
    match view.outputs[index]? with
    | none => emptyNode .v5Outputs (domain "ZTxIdOutputsHash")
    | some output => outputsNode view.bytes [output]
  else
    outputsNode view.bytes view.outputs


/-- Bind one selected transparent input to the same ordinal in the complete
raw resolved-output context. -/
def selectedInputNode (view : Zcash.Transaction.V5.View) (context : Context)
    (index : Nat) : Except Error Node :=
  match selectedInputMessage view context index with
  | some message => .ok (Node.leaf .v5SelectedInput (domain "Zcash___TxInHash") message)
  | none => .error .inputIndex

def ordinaryTransparentSignatureNode (view : Zcash.Transaction.V5.View)
    (context : Context) : Except Error Node :=
  match context.target with
  | .shielded =>
      pure (Node.parent .v5TransparentSignature (domain "ZTxIdTranspaHash")
        [prevoutsNode view.inputs,
          Node.leaf .v5Amounts (domain "ZTxTrAmountsHash") (amountsMessage context.previousOutputs),
          Node.leaf .v5ScriptPubKeys (domain "ZTxTrScriptsHash")
            (scriptPubKeysMessage context.previousOutputs),
          sequenceNode view.inputs,
          outputsNode view.bytes view.outputs,
          emptyNode .v5SelectedInput (domain "Zcash___TxInHash")]
        (leading := hashTypePrefix 0x01))
  | .transparent index hashType => do
      let selected ← selectedInputNode view context index
      pure (Node.parent .v5TransparentSignature (domain "ZTxIdTranspaHash")
        [prevoutsSignatureNode view hashType,
          amountsSignatureNode context hashType,
          scriptsSignatureNode context hashType,
          sequencesSignatureNode view hashType,
          outputsSignatureNode view index hashType,
          selected]
        (leading := hashTypePrefix hashType))

/-- Select the signature-specific transparent child.  This helper is exposed
separately so callers can state mode-specific noninterference without making a
claim about the surrounding effect tree. -/
def transparentSignatureNode (view : Zcash.Transaction.V5.View) (context : Context) :
    Except Error Node :=
  if isCoinbase view || view.inputs.isEmpty then
    .ok (transparentNode view)
  else
    ordinaryTransparentSignatureNode view context

/-- Assemble the four named ZIP 244 signature-root children in wire-specified
order.  The root personalization uses the original embedded branch word. -/
def signatureRoot (view : Zcash.Transaction.V5.View) (transparent : Node) : Node :=
  Node.parent .v5Signature (branchDomain "ZcashTxHash_" view.branchId)
    [headerNode view, transparent, saplingNode view, orchardNode view]

/-- Construct the full ZIP 244 signature tree.  Coinbase and no-input requests
reuse the transaction effect transparent child, but only a shielded target can
reach that special construction. -/
def tree (view : Zcash.Transaction.V5.View) (context : Context) : Except Error Node := do
  checkContext view context
  let transparent ← transparentSignatureNode view context
  pure (signatureRoot view transparent)

/-- Evaluate the checked tree under the supplied BLAKE2b-256 interpretation. -/
def digest (hash : Interpretation) (view : Zcash.Transaction.V5.View) (context : Context) :
    Except Error Signature := do
  let root ← tree view context
  pure ⟨Node.eval hash root⟩

/-- Decode one exact V5 source interval before validating its explicit signing
context; the returned view retains that same original source cursor and span. -/
def decodeExact (hash : Interpretation) (cursor : Cursor) (context : Context) :
    Except Error (Signature × Zcash.Transaction.V5.View) := do
  let view ← (Zcash.Transaction.V5.decodeExact cursor).mapError Error.wire
  let signature ← digest hash view context
  pure (signature, view)

end Zcash.Transaction.SignatureDigest.V5
