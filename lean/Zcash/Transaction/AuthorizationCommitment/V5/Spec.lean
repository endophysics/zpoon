module
import all Init.Data.String.Defs

public import Zcash.Transaction.SignatureDigest.V3.Spec
public import Zcash.Transaction.V5.Spec
public import Zcash.Transaction.Digest.V5.Tree
public import Zcash.Transaction.Digest.V5.Fields

@[expose] public section

namespace Zcash.Transaction.AuthorizationCommitment.V5

open Zcash.Primitives.Blake2b256
open Zcash.Transaction.Digest.V5
open Zcash.Encoding.Fields
open Zcash.Transaction.SignatureDigest.V3 (CompactSizeBytes OrderedJoin)

/-- The authorizing-data commitment is distinct from both the V5 TxID and a
signature digest despite having the same primitive output representation. -/
structure Commitment where
  raw : Digest
  deriving DecidableEq

/-- ZIP 244 A.1 personalization. -/
def transparentPersonalization : Personalization := domain "ZTxAuthTransHash"

/-- ZIP 244 A.2 personalization. -/
def saplingPersonalization : Personalization := domain "ZTxAuthSapliHash"

/-- ZIP 244 A.3 personalization. -/
def orchardPersonalization : Personalization := domain "ZTxAuthOrchaHash"

abbrev InputView := Zcash.Transaction.Transparent.Wire.InputView

/-- ScriptSig's original opaque bytes, framed by the canonical CompactSize
of that script alone. Neither input count nor sequence enters A.1. -/
def ScriptSigBytes (bytes : ByteArray) (input : InputView) (field : ByteArray) : Prop :=
  ∃ countBytes, CompactSizeBytes (input.scriptSig.extract bytes).size countBytes ∧
    OrderedJoin [countBytes, input.scriptSig.extract bytes] field

inductive ScriptSigFields (bytes : ByteArray) : List InputView → List ByteArray → Prop where
  | nil : ScriptSigFields bytes [] []
  | cons {input inputs field fields} : ScriptSigBytes bytes input field →
      ScriptSigFields bytes inputs fields → ScriptSigFields bytes (input :: inputs) (field :: fields)

def TransparentScriptsMessage (view : Zcash.Transaction.V5.View) (message : ByteArray) : Prop :=
  ∃ fields, ScriptSigFields view.bytes view.inputs fields ∧ OrderedJoin fields message

/-- A.2 groups original Sapling proof and signature spans by category. -/
def SaplingAuthorizationMessage (view : Zcash.Transaction.V5.View) (message : ByteArray) : Prop :=
  OrderedJoin (view.sapling.spendProofs.map (·.extract view.bytes) ++
    view.sapling.spendAuthSigs.map (·.extract view.bytes) ++
    view.sapling.outputProofs.map (·.extract view.bytes) ++
    view.sapling.bindingSig.toList.map (·.extract view.bytes)) message

/-- A.3 uses the proof payload, not the proof's framing prefix. -/
def OrchardAuthorizationMessage (view : Zcash.Transaction.V5.View) (message : ByteArray) : Prop :=
  match view.orchard.tail with
  | none => OrderedJoin [] message
  | some tail =>
    OrderedJoin (tail.proof.extract view.bytes ::
      tail.actionSigs.map (·.extract view.bytes) ++ [tail.bindingSig.extract view.bytes]) message

/-- The independent A.1/A.2/A.3 tree relation over the actual retained V5
fields.  This does not mention a provider reply or an implementation result. -/
def TreeSpec (view : Zcash.Transaction.V5.View) (root : Node) : Prop :=
  ∃ transparent sapling orchard,
    TransparentScriptsMessage view transparent ∧
      SaplingAuthorizationMessage view sapling ∧
        OrchardAuthorizationMessage view orchard ∧
          root = Node.parent .v5Auth (branchDomain "ZTxAuthHash_" view.branchId)
            [ Node.leaf .v5AuthTransparent transparentPersonalization transparent
            , Node.leaf .v5AuthSapling saplingPersonalization sapling
            , Node.leaf .v5AuthOrchard orchardPersonalization orchard ]

/-- Source-bound authorization commitment semantics. -/
def Spec (hash : Interpretation) (cursor next : Cursor)
    (view : Zcash.Transaction.V5.View) (commitment : Commitment) : Prop :=
  Zcash.Transaction.V5.ViewWireSpec cursor view next ∧
    ∃ root, TreeSpec view root ∧ commitment.raw = Node.eval hash root

end Zcash.Transaction.AuthorizationCommitment.V5
