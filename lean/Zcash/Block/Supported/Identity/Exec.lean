module

public import Zcash.Block.Supported.Identity.Spec
public import Zcash.Block.Supported.Exec
public import Zcash.Commitments.TransactionMerkle.Exec
public import Zcash.Transaction.Identity.PreV5.Exec

@[expose] public section

namespace Zcash.Block.Supported.Identity

open Zcash.Encoding.Fields (Cursor)
open Zcash.Primitives.Sha256 (Interpretation)
open Zcash.Types (Hash32)

/-- Original complete transaction serializations, in the framing order. -/
def preimages (view : Zcash.Block.Supported.View) : List ByteArray :=
  view.transactions.map fun transaction => transaction.span.extract transaction.cursor.bytes

/-- Assemble the distinct observations carried by the public result. This does
not conflate the historical tail-mutation bit with duplicate transaction IDs. -/
def summarize (headerRoot : Hash32) (ids : List Hash32)
    (tree : Zcash.Commitments.TransactionMerkle.Result) : Result :=
  { ids
    root := tree.root
    mutated := tree.mutated
    matchesHeader := decide (tree.root = headerRoot)
    duplicateIds := Zcash.Commitments.TransactionMerkle.duplicateIds ids }

/-- Compute transaction IDs from original source spans only after every
framed representation has been admitted to the historical identity domain. -/
def fromView (sha : Interpretation) (view : Zcash.Block.Supported.View)
    (_ : IdentityDomain view.transactions) : Result :=
  let ids := (preimages view).map (Zcash.Transaction.Identity.PreV5.identify sha)
  summarize view.header.merkleRoot ids (Zcash.Commitments.TransactionMerkle.reduce sha ids)

/-- Decode one exact supported payload and derive all transaction-tree
observations only when every framed transaction has the pre-V5 identity
representation. -/
def decodeExact (sha : Interpretation) (cursor : Cursor) :
    Except Error (Result × Zcash.Block.Supported.View) :=
  match Zcash.Block.Supported.decodeExact cursor with
  | .error error => .error (.wire error)
  | .ok view =>
      if domain : IdentityDomain view.transactions then
        .ok (fromView sha view domain, view)
      else
        .error .unsupportedIdentity

end Zcash.Block.Supported.Identity
