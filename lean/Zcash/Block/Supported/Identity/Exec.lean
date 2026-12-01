import Zcash.Block.Supported.Identity.Spec
import Zcash.Block.Supported.Exec
import Zcash.Commitments.TransactionMerkle.Exec
import Zcash.Transaction.Identity.PreV5.Exec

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

/-- Compute transaction IDs from the original source spans, then reduce those
ordered IDs with the transaction Merkle algorithm. -/
def fromView (sha : Interpretation) (view : Zcash.Block.Supported.View) : Result :=
  let ids := (preimages view).map (Zcash.Transaction.Identity.PreV5.identify sha)
  summarize view.header.merkleRoot ids (Zcash.Commitments.TransactionMerkle.reduce sha ids)

/-- Decode one exact supported payload and derive all transaction-tree
observations from its original bytes. Unsupported transaction representations
are refused by the supported decoder. -/
def decodeExact (sha : Interpretation) (cursor : Cursor) :
    Except Zcash.Block.Supported.Error (Result × Zcash.Block.Supported.View) := do
  let view ← Zcash.Block.Supported.decodeExact cursor
  pure (fromView sha view, view)

end Zcash.Block.Supported.Identity
