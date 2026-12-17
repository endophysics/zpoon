module
import all Init.Data.String.Defs

public import Zcash.Transaction.AuthorizationCommitment.V5.Spec
public import Zcash.Transaction.V5.Exec

@[expose] public section

namespace Zcash.Transaction.Digest.V5.Fields

open Zcash.Encoding.Fields

/-- Append fields into one accumulator without re-copying the rest for each field. -/
def join (fields : List ByteArray) : ByteArray :=
  fields.foldl ByteArray.fastAppend ByteArray.empty

/-- The field encoding of one transparent `scriptSig`. -/
def transparentScriptField (bytes : ByteArray) (script : Span) : ByteArray :=
  appendVarBytes ByteArray.empty (script.extract bytes)

/-- A.1's script field encodings, in transparent-input order. -/
def transparentScriptFields (view : Zcash.Transaction.V5.View) : List ByteArray :=
  view.inputs.map fun input => transparentScriptField view.bytes input.scriptSig

/-- A.1's exact hash message.  There is no input-count prefix in this message. -/
def transparentScriptsMessage (view : Zcash.Transaction.V5.View) : ByteArray :=
  join (transparentScriptFields view)

/-- A.2's four physical authorization arrays in their ZIP 244 grouping order. -/
def saplingAuthorizationFields (view : Zcash.Transaction.V5.View) : List ByteArray :=
  let sapling := view.sapling
  sapling.spendProofs.map (·.extract view.bytes) ++
    sapling.spendAuthSigs.map (·.extract view.bytes) ++
      sapling.outputProofs.map (·.extract view.bytes) ++
        sapling.bindingSig.toList.map (·.extract view.bytes)

/-- A.2's exact hash message. -/
def saplingAuthorizationMessage (view : Zcash.Transaction.V5.View) : ByteArray :=
  join (saplingAuthorizationFields view)

/-- A.3's physical fields.  The aggregate proof is one opaque payload span;
notably this omits `proofLengthSpan`, the action count, and all flag bits. -/
def orchardAuthorizationFields (view : Zcash.Transaction.V5.View) : List ByteArray :=
  match view.orchard.tail with
  | none => []
  | some tail =>
      tail.proof.extract view.bytes ::
        tail.actionSigs.map (·.extract view.bytes) ++ [tail.bindingSig.extract view.bytes]

/-- A.3's exact hash message.  It has no CompactSize prefix for the proof. -/
def orchardAuthorizationMessage (view : Zcash.Transaction.V5.View) : ByteArray :=
  join (orchardAuthorizationFields view)

end Zcash.Transaction.Digest.V5.Fields

namespace Zcash.Transaction.AuthorizationCommitment.V5

open Zcash.Primitives.Blake2b256
open Zcash.Encoding.Fields
open Zcash.Transaction.Digest.V5

/-- The source-derived ZIP 244 authorization tree.  In particular, the three
children are independent leaves and the root has no TxID child. -/
def tree (view : Zcash.Transaction.V5.View) : Node :=
  Node.parent .v5Auth (branchDomain "ZTxAuthHash_" view.branchId)
    [ Node.leaf .v5AuthTransparent transparentPersonalization
        (Fields.transparentScriptsMessage view)
    , Node.leaf .v5AuthSapling saplingPersonalization
        (Fields.saplingAuthorizationMessage view)
    , Node.leaf .v5AuthOrchard orchardPersonalization
        (Fields.orchardAuthorizationMessage view) ]

/-- Evaluate the complete ZIP 244 authorization tree under the supplied
BLAKE2b interpretation. -/
def digest (hash : Interpretation) (view : Zcash.Transaction.V5.View) : Commitment :=
  ⟨Node.eval hash (tree view)⟩

/-- Decode one exact V5 source interval, retain that source view, and compute
its separate authorizing-data commitment. -/
def decodeExact (hash : Interpretation) (cursor : Cursor) :
    Except Zcash.Transaction.V5.Error (Commitment × Zcash.Transaction.V5.View) := do
  let view ← Zcash.Transaction.V5.decodeExact cursor
  pure (digest hash view, view)

end Zcash.Transaction.AuthorizationCommitment.V5
