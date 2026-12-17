module
import all Init.Data.String.Defs

public import Zcash.Encoding.Words.Exec
public import Zcash.Transaction.Digest.V5.EffectsExec
public import Zcash.Transaction.Digest.V6.Spec

@[expose] public section

namespace Zcash.Transaction.Digest.V6

open Zcash.Encoding.Fields Zcash.Encoding.Words Zcash.Pools
open Zcash.Primitives.Blake2b256


/-- T.1 is built from the five original V6 physical words, never a selected V5
header or a contextual branch substitution. -/
def headerMessage (view : Zcash.Transaction.V6.View) : ByteArray :=
  let out := appendUInt32 ByteArray.empty view.version.original
  let out := appendUInt32 out view.groupId
  let out := appendUInt32 out view.branchId
  let out := appendUInt32 out view.lockTime
  appendUInt32 out view.expiryHeight

/-- The unchanged transparent field encodings are reused only as linear
field writers over the physical V6 front. -/
def prevoutsMessage (view : Zcash.Transaction.V6.View) : ByteArray :=
  Zcash.Transaction.Digest.V5.prevoutsMessage view.inputs

def sequenceMessage (view : Zcash.Transaction.V6.View) : ByteArray :=
  Zcash.Transaction.Digest.V5.sequenceMessage view.inputs

def outputsMessage (view : Zcash.Transaction.V6.View) : ByteArray :=
  Zcash.Transaction.Digest.V5.outputsMessage view.bytes view.outputs

/-- Every V6 Sapling noncompact spend is exactly `cv || rk`; the shared anchor
is deliberately not read here. -/
def saplingSpendNoncompactMessage (spends : List Sapling.WireV5.Spend.View) : ByteArray :=
  spends.foldl (fun out spend =>
    (out.fastAppend spend.cv.toWireBytes).fastAppend spend.rk.toWireBytes) ByteArray.empty

def saplingSpendCompactMessage (spends : List Sapling.WireV5.Spend.View) : ByteArray :=
  Zcash.Transaction.Digest.V5.saplingSpendCompactMessage spends

def saplingOutputCompactMessage (bytes : ByteArray) (outputs : List Sapling.WireV5.Output.View) : ByteArray :=
  Zcash.Transaction.Digest.V5.saplingOutputCompactMessage bytes outputs

def saplingOutputMemoMessage (bytes : ByteArray) (outputs : List Sapling.WireV5.Output.View) : ByteArray :=
  Zcash.Transaction.Digest.V5.saplingOutputMemoMessage bytes outputs

def saplingOutputNoncompactMessage (bytes : ByteArray) (outputs : List Sapling.WireV5.Output.View) : ByteArray :=
  Zcash.Transaction.Digest.V5.saplingOutputNoncompactMessage bytes outputs

def actionCompactMessage (bytes : ByteArray) (actions : List Orchard.WireV5.Action.View) : ByteArray :=
  Zcash.Transaction.Digest.V5.orchardActionCompactMessage bytes actions

def actionMemoMessage (bytes : ByteArray) (actions : List Orchard.WireV5.Action.View) : ByteArray :=
  Zcash.Transaction.Digest.V5.orchardActionMemoMessage bytes actions

def actionNoncompactMessage (bytes : ByteArray) (actions : List Orchard.WireV5.Action.View) : ByteArray :=
  Zcash.Transaction.Digest.V5.orchardActionNoncompactMessage bytes actions

/-- The unchanged T.1/T.2 roles keep their V5 stage names; their enclosing V6
root supplies the V6 transport/version identity. -/
def headerNode (view : Zcash.Transaction.V6.View) : Node :=
  Node.leaf .v5Header (Zcash.Transaction.Digest.V5.domain "ZTxIdHeadersHash") (headerMessage view)

def transparentNode (view : Zcash.Transaction.V6.View) : Node :=
  Zcash.Transaction.Digest.V5.transparentNode view.common

def saplingSpendsNode (view : Zcash.Transaction.V6.View) : Node :=
  match view.sapling.spends with
  | [] => Node.leaf .v5SaplingSpends (Zcash.Transaction.Digest.V5.domain "ZTxIdSSpendsHash") ByteArray.empty
  | spends =>
      let compact := Node.leaf .v5SaplingSpendCompact
        (Zcash.Transaction.Digest.V5.domain "ZTxIdSSpendCHash") (saplingSpendCompactMessage spends)
      let noncompact := Node.leaf .v6SaplingSpendNoncompact
        (Zcash.Transaction.Digest.V5.domain "ZTxIdSSpendNH_v6") (saplingSpendNoncompactMessage spends)
      Node.parent .v5SaplingSpends (Zcash.Transaction.Digest.V5.domain "ZTxIdSSpendsHash")
        [compact, noncompact]

def saplingOutputsNode (view : Zcash.Transaction.V6.View) : Node :=
  match view.sapling.outputs with
  | [] => Node.leaf .v5SaplingOutputs (Zcash.Transaction.Digest.V5.domain "ZTxIdSOutputHash") ByteArray.empty
  | outputs =>
      let compact := Node.leaf .v5SaplingOutputCompact
        (Zcash.Transaction.Digest.V5.domain "ZTxIdSOutC__Hash") (saplingOutputCompactMessage view.bytes outputs)
      let memos := Node.leaf .v5SaplingOutputMemos
        (Zcash.Transaction.Digest.V5.domain "ZTxIdSOutM__Hash") (saplingOutputMemoMessage view.bytes outputs)
      let noncompact := Node.leaf .v5SaplingOutputNoncompact
        (Zcash.Transaction.Digest.V5.domain "ZTxIdSOutN__Hash") (saplingOutputNoncompactMessage view.bytes outputs)
      Node.parent .v5SaplingOutputs (Zcash.Transaction.Digest.V5.domain "ZTxIdSOutputHash")
        [compact, memos, noncompact]

/-- The V6 Sapling effect node has no anchor in its message. -/
def saplingNode (view : Zcash.Transaction.V6.View) : Node :=
  if view.sapling.spends = [] ∧ view.sapling.outputs = [] then
    Node.leaf .v5Sapling (Zcash.Transaction.Digest.V5.domain "ZTxIdSaplingHash") ByteArray.empty
  else
    match view.sapling.balance with
    | some (balance, _) => Node.parent .v5Sapling (Zcash.Transaction.Digest.V5.domain "ZTxIdSaplingHash")
        [saplingSpendsNode view, saplingOutputsNode view] (suffix := appendI64 ByteArray.empty balance)
    | none => Node.leaf .v5Sapling (Zcash.Transaction.Digest.V5.domain "ZTxIdSaplingHash") ByteArray.empty

def actionPoolNode (parent compactStage memoStage noncompactStage :
    Zcash.Primitives.Blake2b256.Batch.Stage) (parentPerson compactPerson memoPerson noncompactPerson : Personalization)
    (bytes : ByteArray) (pool : Orchard.WireV5.View) : Node :=
  match pool.actions, pool.tail with
  | [], _ => Node.leaf parent parentPerson ByteArray.empty
  | actions, some tail =>
      let compact := Node.leaf compactStage compactPerson (actionCompactMessage bytes actions)
      let memos := Node.leaf memoStage memoPerson (actionMemoMessage bytes actions)
      let noncompact := Node.leaf noncompactStage noncompactPerson (actionNoncompactMessage bytes actions)
      let suffix := appendLE ByteArray.empty 1 tail.flags.toNat
      let suffix := appendI64 suffix tail.balance
      Node.parent parent parentPerson [compact, memos, noncompact] (suffix := suffix)
  | _ :: _, none => Node.leaf parent parentPerson ByteArray.empty

/-- Orchard's V6 parent uses its changed domain and raw one-byte flags, but no
anchor. -/
def orchardNode (view : Zcash.Transaction.V6.View) : Node :=
  actionPoolNode .v6Orchard .v5OrchardCompact .v5OrchardMemos .v5OrchardNoncompact
    (Zcash.Transaction.Digest.V5.domain "ZTxIdOrchardH_v6")
    (Zcash.Transaction.Digest.V5.domain "ZTxIdOrcActCHash")
    (Zcash.Transaction.Digest.V5.domain "ZTxIdOrcActMHash")
    (Zcash.Transaction.Digest.V5.domain "ZTxIdOrcActNHash") view.bytes view.orchard

/-- Ironwood is independently sourced and domain-separated even for empty or
byte-identical action contents. -/
def ironwoodNode (view : Zcash.Transaction.V6.View) : Node :=
  actionPoolNode .v6Ironwood .v6IronwoodCompact .v6IronwoodMemos .v6IronwoodNoncompact
    (Zcash.Transaction.Digest.V5.domain "ZTxIdIronwd_H_v6")
    (Zcash.Transaction.Digest.V5.domain "ZTxIdIrnActCH_v6")
    (Zcash.Transaction.Digest.V5.domain "ZTxIdIrnActMH_v6")
    (Zcash.Transaction.Digest.V5.domain "ZTxIdIrnActNH_v6") view.bytes view.ironwood

end Zcash.Transaction.Digest.V6
