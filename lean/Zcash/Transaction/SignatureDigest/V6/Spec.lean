module
import all Init.Data.String.Defs

public import Zcash.Transaction.Digest.V6.Spec
public import Zcash.Transaction.SignatureDigest.V5.Spec
public import Zcash.Transaction.V6.Spec

@[expose] public section

namespace Zcash.Transaction.SignatureDigest.V6

open Zcash.Encoding.Fields
open Zcash.Transaction.Digest.V5
open Zcash.Types

/-- The resolved output consumed by a transparent input.  This is the raw
signed wire value and its outer `scriptPubKey`, not an executed script. -/
abbrev SpentOutput := Zcash.Transaction.SignatureDigest.V5.SpentOutput

/-- ZIP 229 keeps ZIP 244's target and complete previous-output context shape.
The V5 name is reused only for this version-neutral data representation. -/
abbrev Target := Zcash.Transaction.SignatureDigest.V5.Target
abbrev Context := Zcash.Transaction.SignatureDigest.V5.Context

/-- Failures in an explicit V6 signing context occur before any digest tree is
constructed.  `wire` is reserved for the exact V6 source decoder. -/
inductive Error where
  | wire (error : Zcash.Transaction.V6.Error)
  | hashType
  | inputIndex
  | singleOutput
  | contextLength
  | previousOutputValue
  | scriptLength
  | coinbaseTarget
  deriving DecidableEq, Repr

/-- Keep the signature-digest role separate from transaction identity and
authorization commitment, despite the shared BLAKE2b-256 representation. -/
structure Signature where
  raw : Zcash.Primitives.Blake2b256.Digest

/-- A V6 coinbase is one original transparent input with a fully-null outpoint.
The test deliberately ignores script and sequence. -/
def isCoinbase (view : Zcash.Transaction.V6.View) : Bool :=
  match view.inputs with
  | [input] => input.previousOutput.isNull
  | _ => false

/-- The only transparent hash-type bytes admitted by ZIP 244.  This remains an
`Int` predicate so a negative or wider caller tag cannot be truncated first. -/
def LegalHashType (hashType : Int) : Prop :=
  Zcash.Transaction.SignatureDigest.V5.LegalHashType hashType

def AnyoneCanPay (hashType : Int) : Prop :=
  Zcash.Transaction.SignatureDigest.V5.AnyoneCanPay hashType

def NoneMode (hashType : Int) : Prop :=
  Zcash.Transaction.SignatureDigest.V5.NoneMode hashType

def SingleMode (hashType : Int) : Prop :=
  Zcash.Transaction.SignatureDigest.V5.SingleMode hashType

instance (hashType : Int) : Decidable (LegalHashType hashType) := by
  unfold LegalHashType Zcash.Transaction.SignatureDigest.V5.LegalHashType
  infer_instance

instance (hashType : Int) : Decidable (AnyoneCanPay hashType) := by
  unfold AnyoneCanPay Zcash.Transaction.SignatureDigest.V5.AnyoneCanPay
  infer_instance

instance (hashType : Int) : Decidable (NoneMode hashType) := by
  unfold NoneMode Zcash.Transaction.SignatureDigest.V5.NoneMode
  infer_instance

instance (hashType : Int) : Decidable (SingleMode hashType) := by
  unfold SingleMode Zcash.Transaction.SignatureDigest.V5.SingleMode
  infer_instance

/-- The unchanged aggregate previous-output fields are deliberately reused at
field level only.  No V5 selector or V5 effect tree is assumed. -/
abbrev AmountsMessage := Zcash.Transaction.SignatureDigest.V5.AmountsMessage
abbrev ScriptPubKeysMessage := Zcash.Transaction.SignatureDigest.V5.ScriptPubKeysMessage

/-- The selected transparent preimage reuses only the physical common-front
input fields.  The enclosing transaction remains V6 throughout. -/
def SelectedInputMessage (view : Zcash.Transaction.V6.View) (context : Context)
    (index : Nat) (bytes : ByteArray) : Prop :=
  Zcash.Transaction.SignatureDigest.V5.SelectedInputMessage view.common context index bytes

/-- Context representability, target eligibility, and original-ordinal
association.  This deliberately does not claim Script execution, UTXO
provenance, monetary admission, or V5 selection. -/
def ContextValid (view : Zcash.Transaction.V6.View) (context : Context) : Prop :=
  let outputsValid := ∀ output ∈ context.previousOutputs,
    I64InRange output.value ∧ output.scriptPubKey.size ≤ maxCompactSize64
  match context.target with
  | .shielded =>
      if isCoinbase view then context.previousOutputs = []
      else context.previousOutputs.length = view.inputs.length ∧ outputsValid
  | .transparent index hashType =>
      isCoinbase view = false ∧ view.inputs.isEmpty = false ∧ index < view.inputs.length ∧
        LegalHashType hashType ∧ context.previousOutputs.length = view.inputs.length ∧
          outputsValid ∧ (SingleMode hashType → index < view.outputs.length)

/-- ANYONECANPAY replaces only the aggregate prevout leaf with the specified
personalized empty hash. -/
def PrevoutsSignatureNodeSpec (inputs : List Zcash.Transaction.Transparent.Wire.InputView)
    (hashType : Int) (node : Node) : Prop :=
  if AnyoneCanPay hashType then
    node = Node.leaf .v5Prevouts (domain "ZTxIdPrevoutHash") ByteArray.empty
  else
    Zcash.Transaction.Digest.V5.PrevoutsNodeSpec inputs node

def AmountsSignatureNodeSpec (context : Context) (hashType : Int) (node : Node) : Prop :=
  ∃ message,
    (if AnyoneCanPay hashType then message = ByteArray.empty
      else AmountsMessage context.previousOutputs message) ∧
      node = Node.leaf .v5Amounts (domain "ZTxTrAmountsHash") message

def ScriptPubKeysSignatureNodeSpec (context : Context) (hashType : Int) (node : Node) : Prop :=
  ∃ message,
    (if AnyoneCanPay hashType then message = ByteArray.empty
      else ScriptPubKeysMessage context.previousOutputs message) ∧
      node = Node.leaf .v5ScriptPubKeys (domain "ZTxTrScriptsHash") message

/-- NONE and SINGLE retain aggregate source sequences.  Only ANYONECANPAY
selects the personalized-empty sequence leaf. -/
def SequenceSignatureNodeSpec (inputs : List Zcash.Transaction.Transparent.Wire.InputView)
    (hashType : Int) (node : Node) : Prop :=
  if AnyoneCanPay hashType then
    node = Node.leaf .v5Sequence (domain "ZTxIdSequencHash") ByteArray.empty
  else
    Zcash.Transaction.Digest.V5.SequenceNodeSpec inputs node

def OutputsSignatureNodeSpec (view : Zcash.Transaction.V6.View) (index : Nat)
    (hashType : Int) (node : Node) : Prop :=
  if NoneMode hashType then
    node = Node.leaf .v5Outputs (domain "ZTxIdOutputsHash") ByteArray.empty
  else if SingleMode hashType then
    match view.outputs[index]? with
    | none => node = Node.leaf .v5Outputs (domain "ZTxIdOutputsHash") ByteArray.empty
    | some output => Zcash.Transaction.Digest.V5.OutputsNodeSpec view.bytes [output] node
  else
    Zcash.Transaction.Digest.V5.OutputsNodeSpec view.bytes view.outputs node

def SelectedInputSignatureNodeSpec (view : Zcash.Transaction.V6.View) (context : Context)
    (target : Target) (node : Node) : Prop :=
  match target with
  | .shielded => node = Node.leaf .v5SelectedInput (domain "Zcash___TxInHash") ByteArray.empty
  | .transparent index _ =>
      ∃ message,
        SelectedInputMessage view context index message ∧
          node = Node.leaf .v5SelectedInput (domain "Zcash___TxInHash") message

/-- The ordinary transparent signature parent is one checked tag byte and six
raw child digests (193 bytes after child evaluation).  Its nodes retain the V5
role spellings because their transparent mathematics is unchanged. -/
def TransparentSignatureTree (view : Zcash.Transaction.V6.View) (context : Context)
    (effectTransparent node : Node) : Prop :=
  if isCoinbase view || view.inputs.isEmpty then
    node = effectTransparent
  else
    match context.target with
    | .shielded =>
        ∃ (prevouts amounts scripts sequences outputs selected : Node),
          PrevoutsSignatureNodeSpec view.inputs 0x01 prevouts ∧
            AmountsSignatureNodeSpec context 0x01 amounts ∧
            ScriptPubKeysSignatureNodeSpec context 0x01 scripts ∧
            SequenceSignatureNodeSpec view.inputs 0x01 sequences ∧
            OutputsSignatureNodeSpec view 0 0x01 outputs ∧
            SelectedInputSignatureNodeSpec view context .shielded selected ∧
            node = Node.parent .v5TransparentSignature (domain "ZTxIdTranspaHash")
              [prevouts, amounts, scripts, sequences, outputs, selected]
              (leading := ByteArray.empty.push 0x01)
    | .transparent index hashType =>
        ∃ (prevouts amounts scripts sequences outputs selected : Node),
          PrevoutsSignatureNodeSpec view.inputs hashType prevouts ∧
            AmountsSignatureNodeSpec context hashType amounts ∧
            ScriptPubKeysSignatureNodeSpec context hashType scripts ∧
            SequenceSignatureNodeSpec view.inputs hashType sequences ∧
            OutputsSignatureNodeSpec view index hashType outputs ∧
            SelectedInputSignatureNodeSpec view context (.transparent index hashType) selected ∧
            node = Node.parent .v5TransparentSignature (domain "ZTxIdTranspaHash")
              [prevouts, amounts, scripts, sequences, outputs, selected]
              (leading := ByteArray.empty.push (UInt8.ofNat hashType.toNat))

/-- The V6 signature root uses the source header and all three V6 effect pools,
including Ironwood, after the context-selected transparent child. -/
def TreeSpec (view : Zcash.Transaction.V6.View) (context : Context) (node : Node) : Prop :=
  ∃ header effectTransparent sapling orchard ironwood transparent,
    Zcash.Transaction.Digest.V6.ComponentsSpec view header effectTransparent sapling orchard ironwood ∧
      TransparentSignatureTree view context effectTransparent transparent ∧
      node = Node.parent .v6Signature (branchDomain "ZcashTxHash_" view.branchId)
        [header, transparent, sapling, orchard, ironwood]

/-- Independent V6 source/context semantics for a checked signature digest. -/
def DigestSpec (hash : Zcash.Primitives.Blake2b256.Interpretation)
    (view : Zcash.Transaction.V6.View) (context : Context) (signature : Signature) : Prop :=
  Zcash.Transaction.V6.ViewWireSpec view.cursor view view.next ∧ ContextValid view context ∧
    ∃ node, TreeSpec view context node ∧ signature.raw = Node.eval hash node

end Zcash.Transaction.SignatureDigest.V6
