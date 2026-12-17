module
import all Init.Data.String.Defs

public import Zcash.Transaction.Digest.V5.EffectsSpec

@[expose] public section

namespace Zcash.Transaction.Identity.V5

open Zcash.Encoding.Fields
open Zcash.Primitives.Blake2b256
open Zcash.Transaction.Digest.V5

/-- A V5 transaction identifier is raw BLAKE2b output bytes, never display-order bytes. -/
structure TxId where
  raw : Digest
  deriving DecidableEq

/-- Independent ZIP 244 root construction over four independently specified effect branches. -/
def TreeSpec (view : Zcash.Transaction.V5.View) (node : Node) : Prop :=
  ∃ header transparent sapling orchard,
    ComponentsSpec view header transparent sapling orchard ∧
      node = Node.parent .v5TxId (branchDomain "ZcashTxHash_" view.branchId)
        [header, transparent, sapling, orchard]

/-- Pure TxID meaning, deliberately separate from the executable `tree` function. -/
def DigestSpec (hash : Interpretation) (view : Zcash.Transaction.V5.View) (id : TxId) : Prop :=
  ∃ node, TreeSpec view node ∧ id.raw = Node.eval hash node

/-- The public exact-source endpoint: the bounded decoder consumed the entire cursor. -/
def ExactDigest (hash : Interpretation) (cursor : Cursor) (id : TxId)
    (view : Zcash.Transaction.V5.View) : Prop :=
  Zcash.Transaction.V5.ViewWireSpec cursor view { cursor with position := cursor.limit } ∧
    DigestSpec hash view id

end Zcash.Transaction.Identity.V5
