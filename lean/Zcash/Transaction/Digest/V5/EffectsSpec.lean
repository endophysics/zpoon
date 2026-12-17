module
import all Init.Data.String.Defs

public import Zcash.Transaction.Digest.V5.Tree
public import Zcash.Transaction.SignatureDigest.V3.Spec
public import Zcash.Transaction.V5.Spec

@[expose] public section

namespace Zcash.Transaction.Digest.V5

open Zcash.Encoding.Fields Zcash.Encoding.Words Zcash.Pools
open Zcash.Primitives.Blake2b256
open Zcash.Transaction.SignatureDigest.V3


/-- The five original header words are committed in their physical V5 order. -/
def HeaderMessage (view : Zcash.Transaction.V5.View) (message : ByteArray) : Prop :=
  ∃ version group branch lock expiry,
    LEBytes 4 view.version.original.toNat version ∧
      UInt32Bytes view.groupId group ∧
      UInt32Bytes view.branchId branch ∧
      UInt32Bytes view.lockTime lock ∧
      UInt32Bytes view.expiryHeight expiry ∧
      OrderedJoin [version, group, branch, lock, expiry] message

inductive PrevoutFields : List Zcash.Transaction.Transparent.Wire.InputView → List ByteArray → Prop where
  | nil : PrevoutFields [] []
  | cons {input inputs field fields} :
      OutPointBytes input.previousOutput field →
      PrevoutFields inputs fields →
      PrevoutFields (input :: inputs) (field :: fields)

inductive SequenceFields : List Zcash.Transaction.Transparent.Wire.InputView → List ByteArray → Prop where
  | nil : SequenceFields [] []
  | cons {input inputs field fields} :
      UInt32Bytes input.sequence field →
      SequenceFields inputs fields →
      SequenceFields (input :: inputs) (field :: fields)

/-- A transparent output includes its canonical CompactSize script framing. -/
def OutputBytes (bytes : ByteArray) (output : Zcash.Transaction.Transparent.Wire.OutputView)
    (field : ByteArray) : Prop :=
  ∃ value scriptLength,
    I64Bytes output.value value ∧
      CompactSizeBytes (output.scriptPubKey.extract bytes).size scriptLength ∧
      OrderedJoin [value, scriptLength, output.scriptPubKey.extract bytes] field

inductive OutputFields (bytes : ByteArray) :
    List Zcash.Transaction.Transparent.Wire.OutputView → List ByteArray → Prop where
  | nil : OutputFields bytes [] []
  | cons {output outputs field fields} :
      OutputBytes bytes output field →
      OutputFields bytes outputs fields →
      OutputFields bytes (output :: outputs) (field :: fields)

def PrevoutsMessage (inputs : List Zcash.Transaction.Transparent.Wire.InputView)
    (message : ByteArray) : Prop :=
  ∃ fields, PrevoutFields inputs fields ∧ OrderedJoin fields message

def SequenceMessage (inputs : List Zcash.Transaction.Transparent.Wire.InputView)
    (message : ByteArray) : Prop :=
  ∃ fields, SequenceFields inputs fields ∧ OrderedJoin fields message

def OutputsMessage (bytes : ByteArray) (outputs : List Zcash.Transaction.Transparent.Wire.OutputView)
    (message : ByteArray) : Prop :=
  ∃ fields, OutputFields bytes outputs fields ∧ OrderedJoin fields message

/-- The compact Sapling spend leaf has one original nullifier per source spend. -/
inductive SaplingSpendCompactFields :
    List Sapling.WireV5.Spend.View → List ByteArray → Prop where
  | nil : SaplingSpendCompactFields [] []
  | cons {spend spends field fields} :
      Hash32Bytes spend.nullifier field →
      SaplingSpendCompactFields spends fields →
      SaplingSpendCompactFields (spend :: spends) (field :: fields)

/-- A single physical V5 Sapling anchor is included once for every source spend. -/
def SaplingSpendNoncompactField (anchor : Zcash.Types.Hash32)
    (spend : Sapling.WireV5.Spend.View) (field : ByteArray) : Prop :=
  ∃ cv sharedAnchor rk,
    Hash32Bytes spend.cv cv ∧ Hash32Bytes anchor sharedAnchor ∧ Hash32Bytes spend.rk rk ∧
      OrderedJoin [cv, sharedAnchor, rk] field

inductive SaplingSpendNoncompactFields (anchor : Zcash.Types.Hash32) :
    List Sapling.WireV5.Spend.View → List ByteArray → Prop where
  | nil : SaplingSpendNoncompactFields anchor [] []
  | cons {spend spends field fields} :
      SaplingSpendNoncompactField anchor spend field →
      SaplingSpendNoncompactFields anchor spends fields →
      SaplingSpendNoncompactFields anchor (spend :: spends) (field :: fields)

def SaplingSpendCompactMessage (spends : List Sapling.WireV5.Spend.View)
    (message : ByteArray) : Prop :=
  ∃ fields, SaplingSpendCompactFields spends fields ∧ OrderedJoin fields message

def SaplingSpendNoncompactMessage (anchor : Zcash.Types.Hash32)
    (spends : List Sapling.WireV5.Spend.View) (message : ByteArray) : Prop :=
  ∃ fields, SaplingSpendNoncompactFields anchor spends fields ∧ OrderedJoin fields message

/-- The ciphertext partitions are specified as absolute 52/512/16 source slices. -/
def SaplingOutputCompactField (bytes : ByteArray) (output : Sapling.WireV5.Output.View)
    (field : ByteArray) : Prop :=
  ∃ cmu ephemeral compact,
    Hash32Bytes output.cmu cmu ∧ Hash32Bytes output.ephemeralKey ephemeral ∧
      compact = bytes.extract output.encCiphertextSpan.start (output.encCiphertextSpan.start + 52) ∧
      OrderedJoin [cmu, ephemeral, compact] field

def SaplingOutputMemoField (bytes : ByteArray) (output : Sapling.WireV5.Output.View)
    (field : ByteArray) : Prop :=
  field = bytes.extract (output.encCiphertextSpan.start + 52) (output.encCiphertextSpan.start + 564)

def SaplingOutputNoncompactField (bytes : ByteArray) (output : Sapling.WireV5.Output.View)
    (field : ByteArray) : Prop :=
  ∃ cv tag outgoing,
    Hash32Bytes output.cv cv ∧
      tag = bytes.extract (output.encCiphertextSpan.start + 564) (output.encCiphertextSpan.start + 580) ∧
      outgoing = bytes.extract output.outCiphertextSpan.start output.outCiphertextSpan.stop ∧
      OrderedJoin [cv, tag, outgoing] field

inductive SaplingOutputCompactFields (bytes : ByteArray) :
    List Sapling.WireV5.Output.View → List ByteArray → Prop where
  | nil : SaplingOutputCompactFields bytes [] []
  | cons {output outputs field fields} :
      SaplingOutputCompactField bytes output field →
      SaplingOutputCompactFields bytes outputs fields →
      SaplingOutputCompactFields bytes (output :: outputs) (field :: fields)

inductive SaplingOutputMemoFields (bytes : ByteArray) :
    List Sapling.WireV5.Output.View → List ByteArray → Prop where
  | nil : SaplingOutputMemoFields bytes [] []
  | cons {output outputs field fields} :
      SaplingOutputMemoField bytes output field →
      SaplingOutputMemoFields bytes outputs fields →
      SaplingOutputMemoFields bytes (output :: outputs) (field :: fields)

inductive SaplingOutputNoncompactFields (bytes : ByteArray) :
    List Sapling.WireV5.Output.View → List ByteArray → Prop where
  | nil : SaplingOutputNoncompactFields bytes [] []
  | cons {output outputs field fields} :
      SaplingOutputNoncompactField bytes output field →
      SaplingOutputNoncompactFields bytes outputs fields →
      SaplingOutputNoncompactFields bytes (output :: outputs) (field :: fields)

def SaplingOutputCompactMessage (bytes : ByteArray) (outputs : List Sapling.WireV5.Output.View)
    (message : ByteArray) : Prop :=
  ∃ fields, SaplingOutputCompactFields bytes outputs fields ∧ OrderedJoin fields message

def SaplingOutputMemoMessage (bytes : ByteArray) (outputs : List Sapling.WireV5.Output.View)
    (message : ByteArray) : Prop :=
  ∃ fields, SaplingOutputMemoFields bytes outputs fields ∧ OrderedJoin fields message

def SaplingOutputNoncompactMessage (bytes : ByteArray) (outputs : List Sapling.WireV5.Output.View)
    (message : ByteArray) : Prop :=
  ∃ fields, SaplingOutputNoncompactFields bytes outputs fields ∧ OrderedJoin fields message

/-- Orchard compact action data retains the original action order and first 52 bytes. -/
def OrchardActionCompactField (bytes : ByteArray) (action : Orchard.WireV5.Action.View)
    (field : ByteArray) : Prop :=
  ∃ nullifier cmx ephemeral compact,
    Hash32Bytes action.nullifier nullifier ∧ Hash32Bytes action.cmx cmx ∧
      Hash32Bytes action.ephemeralKey ephemeral ∧
      compact = bytes.extract action.encCiphertext.start (action.encCiphertext.start + 52) ∧
      OrderedJoin [nullifier, cmx, ephemeral, compact] field

def OrchardActionMemoField (bytes : ByteArray) (action : Orchard.WireV5.Action.View)
    (field : ByteArray) : Prop :=
  field = bytes.extract (action.encCiphertext.start + 52) (action.encCiphertext.start + 564)

def OrchardActionNoncompactField (bytes : ByteArray) (action : Orchard.WireV5.Action.View)
    (field : ByteArray) : Prop :=
  ∃ cv rk tag outgoing,
    Hash32Bytes action.cv cv ∧ Hash32Bytes action.rk rk ∧
      tag = bytes.extract (action.encCiphertext.start + 564) (action.encCiphertext.start + 580) ∧
      outgoing = bytes.extract action.outCiphertext.start action.outCiphertext.stop ∧
      OrderedJoin [cv, rk, tag, outgoing] field

inductive OrchardActionCompactFields (bytes : ByteArray) :
    List Orchard.WireV5.Action.View → List ByteArray → Prop where
  | nil : OrchardActionCompactFields bytes [] []
  | cons {action actions field fields} :
      OrchardActionCompactField bytes action field →
      OrchardActionCompactFields bytes actions fields →
      OrchardActionCompactFields bytes (action :: actions) (field :: fields)

inductive OrchardActionMemoFields (bytes : ByteArray) :
    List Orchard.WireV5.Action.View → List ByteArray → Prop where
  | nil : OrchardActionMemoFields bytes [] []
  | cons {action actions field fields} :
      OrchardActionMemoField bytes action field →
      OrchardActionMemoFields bytes actions fields →
      OrchardActionMemoFields bytes (action :: actions) (field :: fields)

inductive OrchardActionNoncompactFields (bytes : ByteArray) :
    List Orchard.WireV5.Action.View → List ByteArray → Prop where
  | nil : OrchardActionNoncompactFields bytes [] []
  | cons {action actions field fields} :
      OrchardActionNoncompactField bytes action field →
      OrchardActionNoncompactFields bytes actions fields →
      OrchardActionNoncompactFields bytes (action :: actions) (field :: fields)

def OrchardActionCompactMessage (bytes : ByteArray) (actions : List Orchard.WireV5.Action.View)
    (message : ByteArray) : Prop :=
  ∃ fields, OrchardActionCompactFields bytes actions fields ∧ OrderedJoin fields message

def OrchardActionMemoMessage (bytes : ByteArray) (actions : List Orchard.WireV5.Action.View)
    (message : ByteArray) : Prop :=
  ∃ fields, OrchardActionMemoFields bytes actions fields ∧ OrderedJoin fields message

def OrchardActionNoncompactMessage (bytes : ByteArray) (actions : List Orchard.WireV5.Action.View)
    (message : ByteArray) : Prop :=
  ∃ fields, OrchardActionNoncompactFields bytes actions fields ∧ OrderedJoin fields message

/-- Independent node relations do not mention the executable constructors. -/
def HeaderNodeSpec (view : Zcash.Transaction.V5.View) (node : Node) : Prop :=
  ∃ message, HeaderMessage view message ∧
    node = Node.leaf .v5Header (domain "ZTxIdHeadersHash") message

def PrevoutsNodeSpec (inputs : List Zcash.Transaction.Transparent.Wire.InputView) (node : Node) : Prop :=
  ∃ message, PrevoutsMessage inputs message ∧
    node = Node.leaf .v5Prevouts (domain "ZTxIdPrevoutHash") message

def SequenceNodeSpec (inputs : List Zcash.Transaction.Transparent.Wire.InputView) (node : Node) : Prop :=
  ∃ message, SequenceMessage inputs message ∧
    node = Node.leaf .v5Sequence (domain "ZTxIdSequencHash") message

def OutputsNodeSpec (bytes : ByteArray) (outputs : List Zcash.Transaction.Transparent.Wire.OutputView)
    (node : Node) : Prop :=
  ∃ message, OutputsMessage bytes outputs message ∧
    node = Node.leaf .v5Outputs (domain "ZTxIdOutputsHash") message

def TransparentNodeSpec (view : Zcash.Transaction.V5.View) (node : Node) : Prop :=
  if view.inputs = [] ∧ view.outputs = [] then
    node = Node.leaf .v5Transparent (domain "ZTxIdTranspaHash") ByteArray.empty
  else
    ∃ prevouts sequence outputs,
      PrevoutsNodeSpec view.inputs prevouts ∧ SequenceNodeSpec view.inputs sequence ∧
        OutputsNodeSpec view.bytes view.outputs outputs ∧
        node = Node.parent .v5Transparent (domain "ZTxIdTranspaHash") [prevouts, sequence, outputs]

def SaplingSpendsNodeSpec (view : Zcash.Transaction.V5.View) (node : Node) : Prop :=
  if view.sapling.spends = [] then
    node = Node.leaf .v5SaplingSpends (domain "ZTxIdSSpendsHash") ByteArray.empty
  else
    ∃ anchor compact noncompact compactMessage noncompactMessage,
      view.sapling.anchor = some anchor ∧
      SaplingSpendCompactMessage view.sapling.spends compactMessage ∧
      SaplingSpendNoncompactMessage anchor.1 view.sapling.spends noncompactMessage ∧
      compact = Node.leaf .v5SaplingSpendCompact (domain "ZTxIdSSpendCHash") compactMessage ∧
      noncompact = Node.leaf .v5SaplingSpendNoncompact (domain "ZTxIdSSpendNHash") noncompactMessage ∧
      node = Node.parent .v5SaplingSpends (domain "ZTxIdSSpendsHash") [compact, noncompact]

def SaplingOutputsNodeSpec (view : Zcash.Transaction.V5.View) (node : Node) : Prop :=
  if view.sapling.outputs = [] then
    node = Node.leaf .v5SaplingOutputs (domain "ZTxIdSOutputHash") ByteArray.empty
  else
    ∃ compact memos noncompact compactMessage memoMessage noncompactMessage,
      SaplingOutputCompactMessage view.bytes view.sapling.outputs compactMessage ∧
      SaplingOutputMemoMessage view.bytes view.sapling.outputs memoMessage ∧
      SaplingOutputNoncompactMessage view.bytes view.sapling.outputs noncompactMessage ∧
      compact = Node.leaf .v5SaplingOutputCompact (domain "ZTxIdSOutC__Hash") compactMessage ∧
      memos = Node.leaf .v5SaplingOutputMemos (domain "ZTxIdSOutM__Hash") memoMessage ∧
      noncompact = Node.leaf .v5SaplingOutputNoncompact (domain "ZTxIdSOutN__Hash") noncompactMessage ∧
      node = Node.parent .v5SaplingOutputs (domain "ZTxIdSOutputHash") [compact, memos, noncompact]

def SaplingNodeSpec (view : Zcash.Transaction.V5.View) (node : Node) : Prop :=
  if view.sapling.spends = [] ∧ view.sapling.outputs = [] then
    node = Node.leaf .v5Sapling (domain "ZTxIdSaplingHash") ByteArray.empty
  else
    ∃ spends outputs balance balanceBytes,
      SaplingSpendsNodeSpec view spends ∧ SaplingOutputsNodeSpec view outputs ∧
      view.sapling.balance = some balance ∧ I64Bytes balance.1 balanceBytes ∧
      node = Node.parent .v5Sapling (domain "ZTxIdSaplingHash") [spends, outputs]
        (suffix := balanceBytes)

def OrchardNodeSpec (view : Zcash.Transaction.V5.View) (node : Node) : Prop :=
  if view.orchard.actions = [] then
    node = Node.leaf .v5Orchard (domain "ZTxIdOrchardHash") ByteArray.empty
  else
    ∃ tail compact memos noncompact compactMessage memoMessage noncompactMessage flags balance anchor,
      view.orchard.tail = some tail ∧ LEBytes 1 tail.flags.toNat flags ∧
      I64Bytes tail.balance balance ∧ Hash32Bytes tail.anchor anchor ∧
      OrchardActionCompactMessage view.bytes view.orchard.actions compactMessage ∧
      OrchardActionMemoMessage view.bytes view.orchard.actions memoMessage ∧
      OrchardActionNoncompactMessage view.bytes view.orchard.actions noncompactMessage ∧
      compact = Node.leaf .v5OrchardCompact (domain "ZTxIdOrcActCHash") compactMessage ∧
      memos = Node.leaf .v5OrchardMemos (domain "ZTxIdOrcActMHash") memoMessage ∧
      noncompact = Node.leaf .v5OrchardNoncompact (domain "ZTxIdOrcActNHash") noncompactMessage ∧
      node = Node.parent .v5Orchard (domain "ZTxIdOrchardHash") [compact, memos, noncompact]
        (suffix := flags ++ balance ++ anchor)

/-- Exact source grammar plus the four independently specified effect branches. -/
def ComponentsSpec (view : Zcash.Transaction.V5.View) (header transparent sapling orchard : Node) : Prop :=
  Zcash.Transaction.V5.ViewWireSpec view.cursor view view.next ∧
    HeaderNodeSpec view header ∧ TransparentNodeSpec view transparent ∧
      SaplingNodeSpec view sapling ∧ OrchardNodeSpec view orchard

/-- The exact fields contributing to an effect tree; authorizing data is absent. -/
def saplingSpendEffects (spends : List Sapling.WireV5.Spend.View) :=
  spends.map fun spend => (spend.cv, spend.nullifier, spend.rk)

def saplingOutputEffects (bytes : ByteArray) (outputs : List Sapling.WireV5.Output.View) :=
  outputs.map fun output => (output.cv, output.cmu, output.ephemeralKey,
    bytes.extract output.encCiphertextSpan.start (output.encCiphertextSpan.start + 52),
    bytes.extract (output.encCiphertextSpan.start + 52) (output.encCiphertextSpan.start + 564),
    bytes.extract (output.encCiphertextSpan.start + 564) (output.encCiphertextSpan.start + 580),
    bytes.extract output.outCiphertextSpan.start output.outCiphertextSpan.stop)

def orchardActionEffects (bytes : ByteArray) (actions : List Orchard.WireV5.Action.View) :=
  actions.map fun action => (action.cv, action.nullifier, action.rk, action.cmx, action.ephemeralKey,
    bytes.extract action.encCiphertext.start (action.encCiphertext.start + 52),
    bytes.extract (action.encCiphertext.start + 52) (action.encCiphertext.start + 564),
    bytes.extract (action.encCiphertext.start + 564) (action.encCiphertext.start + 580),
    bytes.extract action.outCiphertext.start action.outCiphertext.stop)

structure EffectInputsAgree (left right : Zcash.Transaction.V5.View) : Prop where
  version : left.version.original = right.version.original
  group : left.groupId = right.groupId
  branch : left.branchId = right.branchId
  lock : left.lockTime = right.lockTime
  expiry : left.expiryHeight = right.expiryHeight
  inputs : left.inputs.map (fun input => (input.previousOutput, input.sequence)) =
    right.inputs.map (fun input => (input.previousOutput, input.sequence))
  outputs : left.outputs.map (fun output => (output.value, output.scriptPubKey.extract left.bytes)) =
    right.outputs.map (fun output => (output.value, output.scriptPubKey.extract right.bytes))
  saplingSpends : saplingSpendEffects left.sapling.spends = saplingSpendEffects right.sapling.spends
  saplingOutputs : saplingOutputEffects left.bytes left.sapling.outputs =
    saplingOutputEffects right.bytes right.sapling.outputs
  saplingBalance : left.sapling.balance.map Prod.fst = right.sapling.balance.map Prod.fst
  saplingAnchor : left.sapling.anchor.map Prod.fst = right.sapling.anchor.map Prod.fst
  orchardActions : orchardActionEffects left.bytes left.orchard.actions =
    orchardActionEffects right.bytes right.orchard.actions
  orchardTail : left.orchard.tail.map (fun tail => (tail.flags, tail.balance, tail.anchor)) =
    right.orchard.tail.map (fun tail => (tail.flags, tail.balance, tail.anchor))

end Zcash.Transaction.Digest.V5
