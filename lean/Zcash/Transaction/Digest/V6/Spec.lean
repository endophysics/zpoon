module
import all Init.Data.String.Defs

public import Zcash.Transaction.Digest.V5.EffectsSpec
public import Zcash.Transaction.SignatureDigest.V3.Spec
public import Zcash.Transaction.V6.Spec

@[expose] public section

namespace Zcash.Transaction.Digest.V6

open Zcash.Encoding.Fields Zcash.Encoding.Words Zcash.Pools
open Zcash.Primitives.Blake2b256
open Zcash.Transaction.SignatureDigest.V3 (OrderedJoin LEBytes UInt32Bytes Hash32Bytes I64Bytes)

/-- V6 shares the tree representation with ZIP 244, but not its root or
component semantics. -/
abbrev Node := Zcash.Transaction.Digest.V5.Node

namespace Node

abbrev leaf := Zcash.Transaction.Digest.V5.Node.leaf
def parent (stage : Zcash.Primitives.Blake2b256.Batch.Stage) (person : Personalization)
    (children : List Zcash.Transaction.Digest.V5.Node)
    (suffix : ByteArray := ByteArray.empty) (leading : ByteArray := ByteArray.empty) :
    Zcash.Transaction.Digest.V5.Node :=
  Zcash.Transaction.Digest.V5.Node.parent stage person children suffix leading
abbrev eval := Zcash.Transaction.Digest.V5.Node.eval

end Node

/-- The five physical header words are preserved as source words.  In
particular this relation does not select V5. -/
def HeaderMessage (view : Zcash.Transaction.V6.View) (message : ByteArray) : Prop :=
  ∃ version group branch lock expiry,
    LEBytes 4 view.version.original.toNat version ∧
      UInt32Bytes view.groupId group ∧
        UInt32Bytes view.branchId branch ∧
          UInt32Bytes view.lockTime lock ∧
            UInt32Bytes view.expiryHeight expiry ∧
              OrderedJoin [version, group, branch, lock, expiry] message

/-- T.1 fixes both its header domain and the five-word source message. -/
def HeaderNodeSpec (view : Zcash.Transaction.V6.View) (node : Node) : Prop :=
  ∃ message, HeaderMessage view message ∧
    node = Node.leaf .v5Header (Zcash.Transaction.Digest.V5.domain "ZTxIdHeadersHash") message


/-- Transparent T.2 fields are unchanged.  This only reuses the field-level
relation on V6's physical front; it does not invoke a V5 transaction tree. -/
abbrev PrevoutsNodeSpec := Zcash.Transaction.Digest.V5.PrevoutsNodeSpec
abbrev SequenceNodeSpec := Zcash.Transaction.Digest.V5.SequenceNodeSpec
abbrev OutputsNodeSpec := Zcash.Transaction.Digest.V5.OutputsNodeSpec
def TransparentNodeSpec (view : Zcash.Transaction.V6.View) (node : Node) : Prop :=
  Zcash.Transaction.V6.ViewWireSpec view.cursor view view.next ∧
    Zcash.Transaction.Digest.V5.TransparentNodeSpec view.common node

/-- V6 omits the physical Sapling anchor from each noncompact spend item. -/
def SaplingSpendNoncompactField (spend : Sapling.WireV5.Spend.View) (field : ByteArray) : Prop :=
  ∃ cv rk,
    Hash32Bytes spend.cv cv ∧ Hash32Bytes spend.rk rk ∧ OrderedJoin [cv, rk] field

inductive SaplingSpendNoncompactFields :
    List Sapling.WireV5.Spend.View → List ByteArray → Prop where
  | nil : SaplingSpendNoncompactFields [] []
  | cons {spend spends field fields} :
      SaplingSpendNoncompactField spend field →
      SaplingSpendNoncompactFields spends fields →
      SaplingSpendNoncompactFields (spend :: spends) (field :: fields)

def SaplingSpendNoncompactMessage (spends : List Sapling.WireV5.Spend.View)
    (message : ByteArray) : Prop :=
  ∃ fields, SaplingSpendNoncompactFields spends fields ∧ OrderedJoin fields message


/-- The V6 Sapling spends branch keeps the inherited compact child but uses a
new domain and anchor-free noncompact child. -/
def SaplingSpendsNodeSpec (view : Zcash.Transaction.V6.View) (node : Node) : Prop :=
  if view.sapling.spends = [] then
    node = Node.leaf .v5SaplingSpends (Zcash.Transaction.Digest.V5.domain "ZTxIdSSpendsHash")
      ByteArray.empty
  else
    ∃ compact noncompact compactMessage noncompactMessage,
      Zcash.Transaction.Digest.V5.SaplingSpendCompactMessage view.sapling.spends compactMessage ∧
        SaplingSpendNoncompactMessage view.sapling.spends noncompactMessage ∧
          compact = Node.leaf .v5SaplingSpendCompact
            (Zcash.Transaction.Digest.V5.domain "ZTxIdSSpendCHash") compactMessage ∧
            noncompact = Node.leaf .v6SaplingSpendNoncompact
              (Zcash.Transaction.Digest.V5.domain "ZTxIdSSpendNH_v6") noncompactMessage ∧
              node = Node.parent .v5SaplingSpends
                (Zcash.Transaction.Digest.V5.domain "ZTxIdSSpendsHash") [compact, noncompact]

/-- Sapling output field partitioning is unchanged and retains the original
ciphertext spans through the V5 field relations. -/
def SaplingOutputsNodeSpec (view : Zcash.Transaction.V6.View) (node : Node) : Prop :=
  if view.sapling.outputs = [] then
    node = Node.leaf .v5SaplingOutputs (Zcash.Transaction.Digest.V5.domain "ZTxIdSOutputHash")
      ByteArray.empty
  else
    ∃ compact memos noncompact compactMessage memoMessage noncompactMessage,
      Zcash.Transaction.Digest.V5.SaplingOutputCompactMessage view.bytes view.sapling.outputs compactMessage ∧
        Zcash.Transaction.Digest.V5.SaplingOutputMemoMessage view.bytes view.sapling.outputs memoMessage ∧
          Zcash.Transaction.Digest.V5.SaplingOutputNoncompactMessage view.bytes view.sapling.outputs noncompactMessage ∧
            compact = Node.leaf .v5SaplingOutputCompact
              (Zcash.Transaction.Digest.V5.domain "ZTxIdSOutC__Hash") compactMessage ∧
              memos = Node.leaf .v5SaplingOutputMemos
                (Zcash.Transaction.Digest.V5.domain "ZTxIdSOutM__Hash") memoMessage ∧
                noncompact = Node.leaf .v5SaplingOutputNoncompact
                  (Zcash.Transaction.Digest.V5.domain "ZTxIdSOutN__Hash") noncompactMessage ∧
                  node = Node.parent .v5SaplingOutputs
                    (Zcash.Transaction.Digest.V5.domain "ZTxIdSOutputHash") [compact, memos, noncompact]

/-- V6's effect-side Sapling parent commits only its two children and balance. -/
def SaplingNodeSpec (view : Zcash.Transaction.V6.View) (node : Node) : Prop :=
  if view.sapling.spends = [] ∧ view.sapling.outputs = [] then
    node = Node.leaf .v5Sapling (Zcash.Transaction.Digest.V5.domain "ZTxIdSaplingHash") ByteArray.empty
  else
    ∃ spends outputs balance balanceBytes,
      SaplingSpendsNodeSpec view spends ∧ SaplingOutputsNodeSpec view outputs ∧
        view.sapling.balance = some balance ∧ I64Bytes balance.1 balanceBytes ∧
          node = Node.parent .v5Sapling (Zcash.Transaction.Digest.V5.domain "ZTxIdSaplingHash")
            [spends, outputs] (suffix := balanceBytes)

/-- The inherited action field partitions are reused for both separately named
V6 action pools. -/
abbrev ActionCompactMessage := Zcash.Transaction.Digest.V5.OrchardActionCompactMessage
abbrev ActionMemoMessage := Zcash.Transaction.Digest.V5.OrchardActionMemoMessage
abbrev ActionNoncompactMessage := Zcash.Transaction.Digest.V5.OrchardActionNoncompactMessage

def OrchardNodeSpec (view : Zcash.Transaction.V6.View) (node : Node) : Prop :=
  if view.orchard.actions = [] then
    node = Node.leaf .v6Orchard (Zcash.Transaction.Digest.V5.domain "ZTxIdOrchardH_v6") ByteArray.empty
  else
    ∃ tail compact memos noncompact compactMessage memoMessage noncompactMessage flags balance,
      view.orchard.tail = some tail ∧ LEBytes 1 tail.flags.toNat flags ∧ I64Bytes tail.balance balance ∧
        ActionCompactMessage view.bytes view.orchard.actions compactMessage ∧
          ActionMemoMessage view.bytes view.orchard.actions memoMessage ∧
            ActionNoncompactMessage view.bytes view.orchard.actions noncompactMessage ∧
              compact = Node.leaf .v5OrchardCompact
                (Zcash.Transaction.Digest.V5.domain "ZTxIdOrcActCHash") compactMessage ∧
                memos = Node.leaf .v5OrchardMemos
                  (Zcash.Transaction.Digest.V5.domain "ZTxIdOrcActMHash") memoMessage ∧
                  noncompact = Node.leaf .v5OrchardNoncompact
                    (Zcash.Transaction.Digest.V5.domain "ZTxIdOrcActNHash") noncompactMessage ∧
                    node = Node.parent .v6Orchard
                      (Zcash.Transaction.Digest.V5.domain "ZTxIdOrchardH_v6") [compact, memos, noncompact]
                        (suffix := flags ++ balance)

def IronwoodNodeSpec (view : Zcash.Transaction.V6.View) (node : Node) : Prop :=
  if view.ironwood.actions = [] then
    node = Node.leaf .v6Ironwood (Zcash.Transaction.Digest.V5.domain "ZTxIdIronwd_H_v6") ByteArray.empty
  else
    ∃ tail compact memos noncompact compactMessage memoMessage noncompactMessage flags balance,
      view.ironwood.tail = some tail ∧ LEBytes 1 tail.flags.toNat flags ∧ I64Bytes tail.balance balance ∧
        ActionCompactMessage view.bytes view.ironwood.actions compactMessage ∧
          ActionMemoMessage view.bytes view.ironwood.actions memoMessage ∧
            ActionNoncompactMessage view.bytes view.ironwood.actions noncompactMessage ∧
              compact = Node.leaf .v6IronwoodCompact
                (Zcash.Transaction.Digest.V5.domain "ZTxIdIrnActCH_v6") compactMessage ∧
                memos = Node.leaf .v6IronwoodMemos
                  (Zcash.Transaction.Digest.V5.domain "ZTxIdIrnActMH_v6") memoMessage ∧
                  noncompact = Node.leaf .v6IronwoodNoncompact
                    (Zcash.Transaction.Digest.V5.domain "ZTxIdIrnActNH_v6") noncompactMessage ∧
                    node = Node.parent .v6Ironwood
                      (Zcash.Transaction.Digest.V5.domain "ZTxIdIronwd_H_v6") [compact, memos, noncompact]
                        (suffix := flags ++ balance)

/-- The source relation names all five V6 TxID children.  Its V5-shaped front is
physical only, while the V6 selector and Ironwood region remain explicit. -/
def ComponentsSpec (view : Zcash.Transaction.V6.View)
    (header transparent sapling orchard ironwood : Node) : Prop :=
  Zcash.Transaction.V6.ViewWireSpec view.cursor view view.next ∧
    HeaderNodeSpec view header ∧ TransparentNodeSpec view transparent ∧
      SaplingNodeSpec view sapling ∧ OrchardNodeSpec view orchard ∧
        IronwoodNodeSpec view ironwood

end Zcash.Transaction.Digest.V6
