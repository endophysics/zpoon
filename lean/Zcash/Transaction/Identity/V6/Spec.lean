module
import all Init.Data.String.Defs

public import Zcash.Transaction.Digest.V6.Spec

@[expose] public section

namespace Zcash.Transaction.Identity.V6

open Zcash.Encoding.Fields
open Zcash.Primitives.Blake2b256
open Zcash.Transaction.Digest.V6

/-- A V6 transaction identifier is primitive-order BLAKE2b-256 output, never a
presentation-order conversion. -/
structure TxId where
  raw : Digest
  deriving DecidableEq

/-- Independent ZIP 229 effect root over all five mandatory V6 children. -/
def TreeSpec (view : Zcash.Transaction.V6.View) (node : Node) : Prop :=
  ∃ header transparent sapling orchard ironwood,
    ComponentsSpec view header transparent sapling orchard ironwood ∧
      node = Node.parent .v6TxId
        (Zcash.Transaction.Digest.V5.branchDomain "ZcashTxHash_" view.branchId)
        [header, transparent, sapling, orchard, ironwood]

/-- Source-bound TxID meaning under an explicit primitive interpretation. -/
def DigestSpec (hash : Interpretation) (view : Zcash.Transaction.V6.View) (id : TxId) : Prop :=
  ∃ node, TreeSpec view node ∧ id.raw = Node.eval hash node

/-- An exact endpoint retains the complete bounded V6 source interval. -/
def ExactDigest (hash : Interpretation) (cursor : Cursor) (id : TxId)
    (view : Zcash.Transaction.V6.View) : Prop :=
  Zcash.Transaction.V6.ViewWireSpec cursor view { cursor with position := cursor.limit } ∧
    DigestSpec hash view id

end Zcash.Transaction.Identity.V6
