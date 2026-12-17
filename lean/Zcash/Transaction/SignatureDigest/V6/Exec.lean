module
import all Init.Data.String.Defs

public import Zcash.Transaction.Digest.V6.Exec
public import Zcash.Transaction.SignatureDigest.V5.Exec
public import Zcash.Transaction.SignatureDigest.V6.Spec
public import Zcash.Transaction.V6.Exec

@[expose] public section

namespace Zcash.Transaction.SignatureDigest.V6

open Zcash.Encoding.Fields
open Zcash.Encoding.Words
open Zcash.Primitives.Blake2b256
open Zcash.Transaction.Digest.V5
open Zcash.Types

/-- The external tag is narrowed only after `checkHashType` has established
that it is one of ZIP 244's six legal one-byte encodings. -/
def hashTypeByte (hashType : Int) : UInt8 := UInt8.ofNat hashType.toNat

def hashTypePrefix (hashType : Int) : ByteArray :=
  ByteArray.empty.push (hashTypeByte hashType)

def anyoneCanPay (hashType : Int) : Bool :=
  decide (AnyoneCanPay hashType)

def noneMode (hashType : Int) : Bool :=
  decide (NoneMode hashType)

def singleMode (hashType : Int) : Bool :=
  decide (SingleMode hashType)

/-- Concatenate checked raw signed-i64 values in original resolved-output order. -/
def amountsMessage (outputs : List SpentOutput) : ByteArray :=
  outputs.foldl (fun out output => appendI64 out output.value) ByteArray.empty

/-- Concatenate each checked outer `scriptPubKey` with its own canonical
CompactSize framing. -/
def scriptPubKeysMessage (outputs : List SpentOutput) : ByteArray :=
  outputs.foldl (fun out output => appendVarBytes out output.scriptPubKey) ByteArray.empty

/-- Build the selected-input preimage from the original V6 transparent input
and exactly the same ordinal of the complete resolved-output vector. -/
def selectedInputMessage (view : Zcash.Transaction.V6.View) (context : Context)
    (index : Nat) : Option ByteArray :=
  Zcash.Transaction.SignatureDigest.V5.selectedInputMessage view.common context index

/-- Reject an unrepresentable external tag before it reaches `UInt8.ofNat`. -/
def checkHashType (hashType : Int) : Except Error Unit :=
  if _ : LegalHashType hashType then .ok () else .error .hashType

/-- Check every supplied raw previous output, including entries not committed by
an ANYONECANPAY aggregate.  This preserves the complete-vector API contract. -/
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

def checkOrdinaryContext (view : Zcash.Transaction.V6.View) (context : Context) : Except Error Unit :=
  if context.previousOutputs.length = view.inputs.length then
    checkPreviousOutputs context.previousOutputs
  else
    .error .contextLength

/-- Validate the explicit raw context only.  Successful validation makes no
claim about Script, UTXO provenance, monetary admission, or V5 selection. -/
def checkContext (view : Zcash.Transaction.V6.View) (context : Context) : Except Error Unit :=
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

/-- A personalized empty leaf is distinct from a literal zero digest. -/
def emptyNode (stage : Zcash.Primitives.Blake2b256.Batch.Stage)
    (person : Personalization) : Node :=
  Node.leaf stage person ByteArray.empty

def prevoutsSignatureNode (view : Zcash.Transaction.V6.View) (hashType : Int) : Node :=
  if AnyoneCanPay hashType then
    emptyNode .v5Prevouts (domain "ZTxIdPrevoutHash")
  else
    Zcash.Transaction.Digest.V5.prevoutsNode view.inputs

def amountsSignatureNode (context : Context) (hashType : Int) : Node :=
  Node.leaf .v5Amounts (domain "ZTxTrAmountsHash")
    (if AnyoneCanPay hashType then ByteArray.empty else amountsMessage context.previousOutputs)

def scriptsSignatureNode (context : Context) (hashType : Int) : Node :=
  Node.leaf .v5ScriptPubKeys (domain "ZTxTrScriptsHash")
    (if AnyoneCanPay hashType then ByteArray.empty else scriptPubKeysMessage context.previousOutputs)

/-- NONE and SINGLE retain all original sequences. -/
def sequencesSignatureNode (view : Zcash.Transaction.V6.View) (hashType : Int) : Node :=
  if anyoneCanPay hashType then
    emptyNode .v5Sequence (domain "ZTxIdSequencHash")
  else
    Zcash.Transaction.Digest.V5.sequenceNode view.inputs

def outputsSignatureNode (view : Zcash.Transaction.V6.View) (index : Nat)
    (hashType : Int) : Node :=
  if NoneMode hashType then
    emptyNode .v5Outputs (domain "ZTxIdOutputsHash")
  else if SingleMode hashType then
    match view.outputs[index]? with
    | none => emptyNode .v5Outputs (domain "ZTxIdOutputsHash")
    | some output => Zcash.Transaction.Digest.V5.outputsNode view.bytes [output]
  else
    Zcash.Transaction.Digest.V5.outputsNode view.bytes view.outputs

/-- Bind the selected original input to the same complete-context ordinal. -/
def selectedInputNode (view : Zcash.Transaction.V6.View) (context : Context)
    (index : Nat) : Except Error Node :=
  match selectedInputMessage view context index with
  | some message => .ok (Node.leaf .v5SelectedInput (domain "Zcash___TxInHash") message)
  | none => .error .inputIndex

/-- The ordinary transparent branch uses fixed ALL components for shielded
requests, and the checked tag-selected components for transparent requests. -/
def ordinaryTransparentSignatureNode (view : Zcash.Transaction.V6.View)
    (context : Context) : Except Error Node :=
  match context.target with
  | .shielded =>
      pure (Node.parent .v5TransparentSignature (domain "ZTxIdTranspaHash")
        [Zcash.Transaction.Digest.V5.prevoutsNode view.inputs,
          Node.leaf .v5Amounts (domain "ZTxTrAmountsHash") (amountsMessage context.previousOutputs),
          Node.leaf .v5ScriptPubKeys (domain "ZTxTrScriptsHash")
            (scriptPubKeysMessage context.previousOutputs),
          Zcash.Transaction.Digest.V5.sequenceNode view.inputs,
          Zcash.Transaction.Digest.V5.outputsNode view.bytes view.outputs,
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

/-- Coinbase and input-free shielded construction reuse the V6 effect-side
transparent child.  A transparent target cannot reach this path. -/
def transparentSignatureNode (view : Zcash.Transaction.V6.View) (context : Context) :
    Except Error Node :=
  if isCoinbase view || view.inputs.isEmpty then
    .ok (Zcash.Transaction.Digest.V6.transparentNode view)
  else
    ordinaryTransparentSignatureNode view context

/-- Assemble the five V6 signature-root children in ZIP 229 order.  The branch
word remains the original source word in the root personalization. -/
def signatureRoot (view : Zcash.Transaction.V6.View) (transparent : Node) : Node :=
  Node.parent .v6Signature (branchDomain "ZcashTxHash_" view.branchId)
    [Zcash.Transaction.Digest.V6.headerNode view, transparent,
      Zcash.Transaction.Digest.V6.saplingNode view, Zcash.Transaction.Digest.V6.orchardNode view,
      Zcash.Transaction.Digest.V6.ironwoodNode view]

/-- Construct the full checked V6 signature tree. -/
def tree (view : Zcash.Transaction.V6.View) (context : Context) : Except Error Node := do
  checkContext view context
  let transparent ← transparentSignatureNode view context
  pure (signatureRoot view transparent)

/-- Evaluate the checked V6 tree under the supplied BLAKE2b-256 interpretation. -/
def digest (hash : Interpretation) (view : Zcash.Transaction.V6.View) (context : Context) :
    Except Error Signature := do
  let root ← tree view context
  pure ⟨Node.eval hash root⟩

/-- Decode one exact V6 source interval before checking its explicit signing
context.  The returned view retains that original V6 cursor and span. -/
def decodeExact (hash : Interpretation) (cursor : Cursor) (context : Context) :
    Except Error (Signature × Zcash.Transaction.V6.View) := do
  let view ← (Zcash.Transaction.V6.decodeExact cursor).mapError Error.wire
  let signature ← digest hash view context
  pure (signature, view)

end Zcash.Transaction.SignatureDigest.V6
