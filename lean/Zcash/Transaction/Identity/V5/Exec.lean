module
import all Init.Data.String.Defs

public import Zcash.Transaction.Digest.V5.EffectsExec
public import Zcash.Transaction.Identity.V5.Spec
public import Zcash.Transaction.V5.Exec

@[expose] public section

namespace Zcash.Transaction.Identity.V5

open Zcash.Primitives.Blake2b256
open Zcash.Transaction.Digest.V5

/-- The ZIP 244 root always has exactly header, transparent, Sapling, Orchard order. -/
def tree (view : Zcash.Transaction.V5.View) : Node :=
  Node.parent .v5TxId (branchDomain "ZcashTxHash_" view.branchId)
    [headerNode view, transparentNode view, saplingNode view, orchardNode view]

def digest (hash : Interpretation) (view : Zcash.Transaction.V5.View) : TxId :=
  ⟨Node.eval hash (tree view)⟩

/-- Decode one complete bounded V5 source interval before exposing its ZIP 244 TxID. -/
def decodeExact (hash : Interpretation) (cursor : Zcash.Encoding.Fields.Cursor) :
    Except Zcash.Transaction.V5.Error (TxId × Zcash.Transaction.V5.View) := do
  let view ← Zcash.Transaction.V5.decodeExact cursor
  pure (digest hash view, view)

end Zcash.Transaction.Identity.V5
