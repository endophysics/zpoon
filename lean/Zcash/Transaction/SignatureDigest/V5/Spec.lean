module
import all Init.Data.String.Defs

public import Zcash.Transaction.Digest.V5.EffectsSpec
public import Zcash.Transaction.SignatureDigest.V3.Spec
public import Zcash.Transaction.V5.Spec

@[expose] public section

namespace Zcash.Transaction.SignatureDigest.V5

open Zcash.Encoding.Fields
open Zcash.Transaction.SignatureDigest.V3
open Zcash.Transaction.Digest.V5
open Zcash.Types

/-- The resolved output consumed by a transparent input.  It deliberately keeps
only the raw signed wire value and the outer `scriptPubKey`. -/
abbrev SpentOutput := Zcash.Transaction.Transparent.Wire.Output

/-- A shielded authorization has no transparent-input suffix.  A transparent
request retains both its source ordinal and the untruncated external tag. -/
inductive Target where
  | shielded
  | transparent (index : Nat) (hashType : Int)
  deriving DecidableEq

structure Context where
  target : Target
  previousOutputs : List SpentOutput
  deriving DecidableEq

/-- Failures in the supplied signing context occur before primitive hashing.
`wire` is reserved for the exact V5 source decoder. -/
inductive Error where
  | wire (error : Zcash.Transaction.V5.Error)
  | hashType
  | inputIndex
  | singleOutput
  | contextLength
  | previousOutputValue
  | scriptLength
  | coinbaseTarget
  deriving DecidableEq, Repr

/-- Keep signature digests distinct from transaction identities and authorization
commitments even though all are raw BLAKE2b-256 outputs. -/
structure Signature where
  raw : Zcash.Primitives.Blake2b256.Digest

/-- A V5 coinbase is exactly one transparent input with the fully-null outpoint.
The script and sequence are intentionally irrelevant to this shape test. -/
def isCoinbase (view : Zcash.Transaction.V5.View) : Bool :=
  match view.inputs with
  | [input] => input.previousOutput.isNull
  | _ => false

/-- The only transparent tag values admitted by ZIP 244.  This predicate is on
`Int` so negative and wider caller values cannot be truncated into a byte. -/
def LegalHashType (hashType : Int) : Prop :=
  hashType = 0x01 ∨ hashType = 0x02 ∨ hashType = 0x03 ∨
    hashType = 0x81 ∨ hashType = 0x82 ∨ hashType = 0x83

def AnyoneCanPay (hashType : Int) : Prop :=
  hashType = 0x81 ∨ hashType = 0x82 ∨ hashType = 0x83

def NoneMode (hashType : Int) : Prop := hashType = 0x02 ∨ hashType = 0x82

def SingleMode (hashType : Int) : Prop := hashType = 0x03 ∨ hashType = 0x83

instance (hashType : Int) : Decidable (LegalHashType hashType) := by
  unfold LegalHashType
  infer_instance

instance (hashType : Int) : Decidable (AnyoneCanPay hashType) := by
  unfold AnyoneCanPay
  infer_instance

instance (hashType : Int) : Decidable (NoneMode hashType) := by
  unfold NoneMode
  infer_instance

instance (hashType : Int) : Decidable (SingleMode hashType) := by
  unfold SingleMode
  infer_instance

/-- The source relation for one raw resolved output contribution. -/
def SpentOutputBytes (output : SpentOutput) (bytes : ByteArray) : Prop :=
  ∃ value scriptLength,
    I64Bytes output.value value ∧
      CompactSizeBytes output.scriptPubKey.size scriptLength ∧
      OrderedJoin [value, scriptLength, output.scriptPubKey] bytes

inductive AmountFields : List SpentOutput → List ByteArray → Prop where
  | nil : AmountFields [] []
  | cons {output outputs bytes fields} :
      I64Bytes output.value bytes →
      AmountFields outputs fields →
      AmountFields (output :: outputs) (bytes :: fields)

inductive ScriptPubKeyFields : List SpentOutput → List ByteArray → Prop where
  | nil : ScriptPubKeyFields [] []
  | cons {output outputs bytes fields} (scriptLength : ByteArray) :
      CompactSizeBytes output.scriptPubKey.size scriptLength →
      bytes = scriptLength ++ output.scriptPubKey →
      ScriptPubKeyFields outputs fields →
      ScriptPubKeyFields (output :: outputs) (bytes :: fields)

/-- Each amount is an independent signed i64 word in input order. -/
def AmountsMessage (outputs : List SpentOutput) (bytes : ByteArray) : Prop :=
  ∃ fields, AmountFields outputs fields ∧ OrderedJoin fields bytes

/-- Each script is framed by its own canonical CompactSize field in input order. -/
def ScriptPubKeysMessage (outputs : List SpentOutput) (bytes : ByteArray) : Prop :=
  ∃ fields, ScriptPubKeyFields outputs fields ∧ OrderedJoin fields bytes

/-- The selected transparent input uses the same indexed resolved output as the
aggregate amount and script commitments. -/
def SelectedInputMessage (view : Zcash.Transaction.V5.View) (context : Context)
    (index : Nat) (bytes : ByteArray) : Prop :=
  match view.inputs[index]?, context.previousOutputs[index]? with
  | some input, some output =>
      ∃ outpoint value scriptLength sequence,
        OutPointBytes input.previousOutput outpoint ∧
          I64Bytes output.value value ∧
          CompactSizeBytes output.scriptPubKey.size scriptLength ∧
          UInt32Bytes input.sequence sequence ∧
          OrderedJoin [outpoint, value, scriptLength, output.scriptPubKey, sequence] bytes
  | _, _ => False

/-- Context representability and target association, independent of source
admission, Script execution, and UTXO provenance.  Ordinary shielded requests
also require the whole ordered resolved-output vector. -/
def ContextValid (view : Zcash.Transaction.V5.View) (context : Context) : Prop :=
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

/-- The signing selector may replace only the raw prevout leaf with its
personalized empty form under ANYONECANPAY. -/
def PrevoutsSignatureNodeSpec (inputs : List Zcash.Transaction.Transparent.Wire.InputView)
    (hashType : Int) (node : Node) : Prop :=
  if AnyoneCanPay hashType then
    node = Node.leaf .v5Prevouts (domain "ZTxIdPrevoutHash") ByteArray.empty
  else
    PrevoutsNodeSpec inputs node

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

/-- ZIP 244 suppresses the aggregate sequence only for ANYONECANPAY.  NONE
and SINGLE retain every original sequence, unlike the pre-V5 construction. -/
def SequenceSignatureNodeSpec (inputs : List Zcash.Transaction.Transparent.Wire.InputView)
    (hashType : Int) (node : Node) : Prop :=
  if AnyoneCanPay hashType then
    node = Node.leaf .v5Sequence (domain "ZTxIdSequencHash") ByteArray.empty
  else
    SequenceNodeSpec inputs node

def OutputsSignatureNodeSpec (view : Zcash.Transaction.V5.View) (index : Nat)
    (hashType : Int) (node : Node) : Prop :=
  if NoneMode hashType then
    node = Node.leaf .v5Outputs (domain "ZTxIdOutputsHash") ByteArray.empty
  else if SingleMode hashType then
    match view.outputs[index]? with
    | none => node = Node.leaf .v5Outputs (domain "ZTxIdOutputsHash") ByteArray.empty
    | some output => OutputsNodeSpec view.bytes [output] node
  else
    OutputsNodeSpec view.bytes view.outputs node

def SelectedInputSignatureNodeSpec (view : Zcash.Transaction.V5.View) (context : Context)
    (target : Target) (node : Node) : Prop :=
  match target with
  | .shielded => node = Node.leaf .v5SelectedInput (domain "Zcash___TxInHash") ByteArray.empty
  | .transparent index _ =>
      ∃ message,
        SelectedInputMessage view context index message ∧
          node = Node.leaf .v5SelectedInput (domain "Zcash___TxInHash") message

/-- An independent description of the six transparent signature components.
`effectTransparent` is the independently described raw transparent child from
the shared effect tree; this relation only selects and combines it according to
the signing context. -/
def TransparentSignatureTree (view : Zcash.Transaction.V5.View) (context : Context)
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

/-- The V5 signature root commits the three unmodified source-derived effect
components and its context-selected transparent component in the specified order. -/
def TreeSpec (view : Zcash.Transaction.V5.View) (context : Context) (node : Node) : Prop :=
  ∃ header effectTransparent sapling orchard transparent,
    ComponentsSpec view header effectTransparent sapling orchard ∧
      TransparentSignatureTree view context effectTransparent transparent ∧
      node = Node.parent .v5Signature (branchDomain "ZcashTxHash_" view.branchId)
        [header, transparent, sapling, orchard]

/-- Independent source-and-context semantics for a V5 signature digest. -/
def DigestSpec (hash : Zcash.Primitives.Blake2b256.Interpretation)
    (view : Zcash.Transaction.V5.View) (context : Context) (signature : Signature) : Prop :=
  Zcash.Transaction.V5.ViewWireSpec view.cursor view view.next ∧ ContextValid view context ∧
    ∃ node, TreeSpec view context node ∧ signature.raw = Node.eval hash node

end Zcash.Transaction.SignatureDigest.V5
