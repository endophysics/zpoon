module
import all Init.Data.String.Defs

public import Zcash.Transaction.AuthorizationCommitment.V6.Spec
public import Zcash.Transaction.V6.Exec

@[expose] public section

namespace Zcash.Transaction.AuthorizationCommitment.V6

open Zcash.Encoding.Fields Zcash.Pools
open Zcash.Primitives.Blake2b256
open Zcash.Transaction.Digest.V6

def join (fields : List ByteArray) : ByteArray :=
  fields.foldl ByteArray.fastAppend ByteArray.empty

def transparentScriptField (bytes : ByteArray) (script : Span) : ByteArray :=
  appendVarBytes ByteArray.empty (script.extract bytes)

/-- A.1 script fields in original transparent-input order. -/
def transparentScriptFields (view : Zcash.Transaction.V6.View) : List ByteArray :=
  view.inputs.map fun input => transparentScriptField view.bytes input.scriptSig

def transparentScriptsMessage (view : Zcash.Transaction.V6.View) : ByteArray :=
  join (transparentScriptFields view)

/-- A.2 preserves proof/signature category order and appends the physical
shared anchor once, after the binding signature, iff spends are present. -/
def saplingAuthorizationFields (view : Zcash.Transaction.V6.View) : List ByteArray :=
  view.sapling.spendProofs.map (·.extract view.bytes) ++
    view.sapling.spendAuthSigs.map (·.extract view.bytes) ++
      view.sapling.outputProofs.map (·.extract view.bytes) ++
        view.sapling.bindingSig.toList.map (·.extract view.bytes) ++
          (if view.sapling.spends = [] then [] else view.sapling.anchor.toList.map (fun anchor => anchor.1.toWireBytes))

def saplingAuthorizationMessage (view : Zcash.Transaction.V6.View) : ByteArray :=
  join (saplingAuthorizationFields view)

def actionAuthorizationFields (bytes : ByteArray) (pool : Orchard.WireV5.View) : List ByteArray :=
  match pool.tail with
  | none => []
  | some tail => tail.proof.extract bytes ::
      tail.actionSigs.map (·.extract bytes) ++ [tail.bindingSig.extract bytes, tail.anchor.toWireBytes]

def orchardAuthorizationFields (view : Zcash.Transaction.V6.View) : List ByteArray :=
  actionAuthorizationFields view.bytes view.orchard

def orchardAuthorizationMessage (view : Zcash.Transaction.V6.View) : ByteArray :=
  join (orchardAuthorizationFields view)

def ironwoodAuthorizationFields (view : Zcash.Transaction.V6.View) : List ByteArray :=
  actionAuthorizationFields view.bytes view.ironwood

def ironwoodAuthorizationMessage (view : Zcash.Transaction.V6.View) : ByteArray :=
  join (ironwoodAuthorizationFields view)

/-- Four source-derived authorization leaves; no TxID/effect child is added. -/
def tree (view : Zcash.Transaction.V6.View) : Node :=
  Node.parent .v6Auth (Zcash.Transaction.Digest.V5.branchDomain "ZTxAuthHash_" view.branchId)
    [ Node.leaf .v5AuthTransparent transparentPersonalization (transparentScriptsMessage view)
    , Node.leaf .v6AuthSapling saplingPersonalization (saplingAuthorizationMessage view)
    , Node.leaf .v6AuthOrchard orchardPersonalization (orchardAuthorizationMessage view)
    , Node.leaf .v6AuthIronwood ironwoodPersonalization (ironwoodAuthorizationMessage view) ]

def digest (hash : Interpretation) (view : Zcash.Transaction.V6.View) : Commitment :=
  ⟨Node.eval hash (tree view)⟩

/-- The endpoint accepts only a complete bounded V6 source interval. -/
def decodeExact (hash : Interpretation) (cursor : Cursor) :
    Except Zcash.Transaction.V6.Error (Commitment × Zcash.Transaction.V6.View) := do
  let view ← Zcash.Transaction.V6.decodeExact cursor
  pure (digest hash view, view)

end Zcash.Transaction.AuthorizationCommitment.V6
