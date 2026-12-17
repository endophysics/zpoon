module
import all Init.Data.String.Defs

public import Zcash.Transaction.Digest.V5.EffectsSpec
public import Zcash.Encoding.Fields.CompositionExec
public import Zcash.Encoding.Words.Exec

@[expose] public section

namespace Zcash.Transaction.Digest.V5

open Zcash.Encoding.Fields Zcash.Encoding.Words Zcash.Pools
open Zcash.Primitives.Blake2b256


def appendHash (out : ByteArray) (hash : Zcash.Types.Hash32) : ByteArray :=
  out.fastAppend hash.toWireBytes

def appendOutPoint (out : ByteArray) (point : Zcash.Types.OutPoint) : ByteArray :=
  appendUInt32 (appendHash out point.hash) point.index

/-- T.1: original V5 header words, rather than a re-encoded transaction body. -/
def headerMessage (view : Zcash.Transaction.V5.View) : ByteArray :=
  let out := appendUInt32 ByteArray.empty view.version.original
  let out := appendUInt32 out view.groupId
  let out := appendUInt32 out view.branchId
  let out := appendUInt32 out view.lockTime
  appendUInt32 out view.expiryHeight

def prevoutsMessage (inputs : List Zcash.Transaction.Transparent.Wire.InputView) : ByteArray :=
  inputs.foldl (fun out input => appendOutPoint out input.previousOutput) ByteArray.empty

def sequenceMessage (inputs : List Zcash.Transaction.Transparent.Wire.InputView) : ByteArray :=
  inputs.foldl (fun out input => appendUInt32 out input.sequence) ByteArray.empty

private def appendOutput (bytes out : ByteArray) (output : Zcash.Transaction.Transparent.Wire.OutputView) : ByteArray :=
  appendVarBytes (appendI64 out output.value) (output.scriptPubKey.extract bytes)

@[no_expose]
def outputsMessage (bytes : ByteArray) (outputs : List Zcash.Transaction.Transparent.Wire.OutputView) : ByteArray :=
  outputs.foldl (appendOutput bytes) ByteArray.empty

def saplingSpendCompactMessage (spends : List Sapling.WireV5.Spend.View) : ByteArray :=
  spends.foldl (fun out spend => appendHash out spend.nullifier) ByteArray.empty

def saplingSpendNoncompactMessage (anchor : Zcash.Types.Hash32)
    (spends : List Sapling.WireV5.Spend.View) : ByteArray :=
  spends.foldl (fun out spend => appendHash (appendHash (appendHash out spend.cv) anchor) spend.rk)
    ByteArray.empty

def saplingOutputCompactMessage (bytes : ByteArray)
    (outputs : List Sapling.WireV5.Output.View) : ByteArray :=
  outputs.foldl (fun out output =>
    let out := appendHash (appendHash out output.cmu) output.ephemeralKey
    out.fastAppend (bytes.extract output.encCiphertextSpan.start (output.encCiphertextSpan.start + 52)))
    ByteArray.empty

def saplingOutputMemoMessage (bytes : ByteArray)
    (outputs : List Sapling.WireV5.Output.View) : ByteArray :=
  outputs.foldl (fun out output => out.fastAppend
    (bytes.extract (output.encCiphertextSpan.start + 52) (output.encCiphertextSpan.start + 564)))
    ByteArray.empty

def saplingOutputNoncompactMessage (bytes : ByteArray)
    (outputs : List Sapling.WireV5.Output.View) : ByteArray :=
  outputs.foldl (fun out output =>
    let out := appendHash out output.cv
    let out := out.fastAppend (bytes.extract (output.encCiphertextSpan.start + 564)
      (output.encCiphertextSpan.start + 580))
    out.fastAppend (bytes.extract output.outCiphertextSpan.start output.outCiphertextSpan.stop))
    ByteArray.empty

def orchardActionCompactMessage (bytes : ByteArray)
    (actions : List Orchard.WireV5.Action.View) : ByteArray :=
  actions.foldl (fun out action =>
    let out := appendHash (appendHash (appendHash out action.nullifier) action.cmx) action.ephemeralKey
    out.fastAppend (bytes.extract action.encCiphertext.start (action.encCiphertext.start + 52)))
    ByteArray.empty

def orchardActionMemoMessage (bytes : ByteArray)
    (actions : List Orchard.WireV5.Action.View) : ByteArray :=
  actions.foldl (fun out action => out.fastAppend
    (bytes.extract (action.encCiphertext.start + 52) (action.encCiphertext.start + 564)))
    ByteArray.empty

def orchardActionNoncompactMessage (bytes : ByteArray)
    (actions : List Orchard.WireV5.Action.View) : ByteArray :=
  actions.foldl (fun out action =>
    let out := appendHash (appendHash out action.cv) action.rk
    let out := out.fastAppend (bytes.extract (action.encCiphertext.start + 564)
      (action.encCiphertext.start + 580))
    out.fastAppend (bytes.extract action.outCiphertext.start action.outCiphertext.stop))
    ByteArray.empty

/-- Reusable transparent leaves. Signature hashing selects among these without building
unrelated shielded branches. -/
def prevoutsNode (inputs : List Zcash.Transaction.Transparent.Wire.InputView) : Node :=
  Node.leaf .v5Prevouts (domain "ZTxIdPrevoutHash") (prevoutsMessage inputs)

def sequenceNode (inputs : List Zcash.Transaction.Transparent.Wire.InputView) : Node :=
  Node.leaf .v5Sequence (domain "ZTxIdSequencHash") (sequenceMessage inputs)

def outputsNode (bytes : ByteArray) (outputs : List Zcash.Transaction.Transparent.Wire.OutputView) : Node :=
  Node.leaf .v5Outputs (domain "ZTxIdOutputsHash") (outputsMessage bytes outputs)

/-- Reusable T.1 branch. -/
def headerNode (view : Zcash.Transaction.V5.View) : Node :=
  Node.leaf .v5Header (domain "ZTxIdHeadersHash") (headerMessage view)

/-- T.2 preserves the absent-parent empty hash distinction. -/
def transparentNode (view : Zcash.Transaction.V5.View) : Node :=
  if view.inputs = [] ∧ view.outputs = [] then
    Node.leaf .v5Transparent (domain "ZTxIdTranspaHash") ByteArray.empty
  else
    Node.parent .v5Transparent (domain "ZTxIdTranspaHash")
      [prevoutsNode view.inputs, sequenceNode view.inputs, outputsNode view.bytes view.outputs]

def saplingSpendsNode (view : Zcash.Transaction.V5.View) : Node :=
  match view.sapling.spends, view.sapling.anchor with
  | [], _ => Node.leaf .v5SaplingSpends (domain "ZTxIdSSpendsHash") ByteArray.empty
  | spends, some (anchor, _) =>
    let compact := Node.leaf .v5SaplingSpendCompact (domain "ZTxIdSSpendCHash")
      (saplingSpendCompactMessage spends)
    let noncompact := Node.leaf .v5SaplingSpendNoncompact (domain "ZTxIdSSpendNHash")
      (saplingSpendNoncompactMessage anchor spends)
    Node.parent .v5SaplingSpends (domain "ZTxIdSSpendsHash") [compact, noncompact]
  | _ :: _, none => Node.leaf .v5SaplingSpends (domain "ZTxIdSSpendsHash") ByteArray.empty

def saplingOutputsNode (view : Zcash.Transaction.V5.View) : Node :=
  match view.sapling.outputs with
  | [] => Node.leaf .v5SaplingOutputs (domain "ZTxIdSOutputHash") ByteArray.empty
  | outputs =>
    let compact := Node.leaf .v5SaplingOutputCompact (domain "ZTxIdSOutC__Hash")
      (saplingOutputCompactMessage view.bytes outputs)
    let memos := Node.leaf .v5SaplingOutputMemos (domain "ZTxIdSOutM__Hash")
      (saplingOutputMemoMessage view.bytes outputs)
    let noncompact := Node.leaf .v5SaplingOutputNoncompact (domain "ZTxIdSOutN__Hash")
      (saplingOutputNoncompactMessage view.bytes outputs)
    Node.parent .v5SaplingOutputs (domain "ZTxIdSOutputHash") [compact, memos, noncompact]

/-- T.3 uses the shared-anchor spend branch only when the source has spends. -/
def saplingNode (view : Zcash.Transaction.V5.View) : Node :=
  if view.sapling.spends = [] ∧ view.sapling.outputs = [] then
    Node.leaf .v5Sapling (domain "ZTxIdSaplingHash") ByteArray.empty
  else
    match view.sapling.balance with
    | some (balance, _) =>
      Node.parent .v5Sapling (domain "ZTxIdSaplingHash")
        [saplingSpendsNode view, saplingOutputsNode view]
        (suffix := appendI64 ByteArray.empty balance)
    | none => Node.leaf .v5Sapling (domain "ZTxIdSaplingHash") ByteArray.empty

/-- T.4 retains the raw flags byte and excludes all Orchard authorization data. -/
def orchardNode (view : Zcash.Transaction.V5.View) : Node :=
  match view.orchard.actions, view.orchard.tail with
  | [], _ => Node.leaf .v5Orchard (domain "ZTxIdOrchardHash") ByteArray.empty
  | actions, some tail =>
    let compact := Node.leaf .v5OrchardCompact (domain "ZTxIdOrcActCHash")
      (orchardActionCompactMessage view.bytes actions)
    let memos := Node.leaf .v5OrchardMemos (domain "ZTxIdOrcActMHash")
      (orchardActionMemoMessage view.bytes actions)
    let noncompact := Node.leaf .v5OrchardNoncompact (domain "ZTxIdOrcActNHash")
      (orchardActionNoncompactMessage view.bytes actions)
    let suffix := appendLE ByteArray.empty 1 tail.flags.toNat
    let suffix := appendI64 suffix tail.balance
    let suffix := appendHash suffix tail.anchor
    Node.parent .v5Orchard (domain "ZTxIdOrchardHash") [compact, memos, noncompact]
      (suffix := suffix)
  | _ :: _, none => Node.leaf .v5Orchard (domain "ZTxIdOrchardHash") ByteArray.empty

end Zcash.Transaction.Digest.V5
