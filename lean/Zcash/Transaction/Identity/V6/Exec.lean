module
import all Init.Data.String.Defs

public import Zcash.Transaction.Digest.V6.Exec
public import Zcash.Transaction.Identity.V6.Spec
public import Zcash.Transaction.V6.Exec

@[expose] public section

namespace Zcash.Transaction.Identity.V6

open Zcash.Primitives.Blake2b256
open Zcash.Transaction.Digest.V6

/-- ZIP 229's TxID root always contains Ironwood as its fifth child. -/
def tree (view : Zcash.Transaction.V6.View) : Node :=
  Node.parent .v6TxId (Zcash.Transaction.Digest.V5.branchDomain "ZcashTxHash_" view.branchId)
    [headerNode view, transparentNode view, saplingNode view, orchardNode view, ironwoodNode view]

def digest (hash : Interpretation) (view : Zcash.Transaction.V6.View) : TxId :=
  ⟨Node.eval hash (tree view)⟩

/-- Decode one entire V6 interval and retain the exact source view with its
computed TxID. -/
def decodeExact (hash : Interpretation) (cursor : Zcash.Encoding.Fields.Cursor) :
    Except Zcash.Transaction.V6.Error (TxId × Zcash.Transaction.V6.View) := do
  let view ← Zcash.Transaction.V6.decodeExact cursor
  pure (digest hash view, view)

end Zcash.Transaction.Identity.V6
