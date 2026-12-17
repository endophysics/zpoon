module
import all Init.Data.String.Defs

public import Zcash.Transaction.Digest.V6.Spec
public import Zcash.Transaction.SignatureDigest.V3.Spec

@[expose] public section

namespace Zcash.Transaction.AuthorizationCommitment.V6

open Zcash.Encoding.Fields Zcash.Pools
open Zcash.Primitives.Blake2b256
open Zcash.Transaction.SignatureDigest.V3 (CompactSizeBytes OrderedJoin)
open Zcash.Transaction.Digest.V6

/-- The V6 authorizing-data commitment is distinct from TxID and signatures. -/
structure Commitment where
  raw : Digest
  deriving DecidableEq

def transparentPersonalization : Personalization :=
  Zcash.Transaction.Digest.V5.domain "ZTxAuthTransHash"
def saplingPersonalization : Personalization :=
  Zcash.Transaction.Digest.V5.domain "ZTxAuthSapliH_v6"
def orchardPersonalization : Personalization :=
  Zcash.Transaction.Digest.V5.domain "ZTxAuthOrchaH_v6"
def ironwoodPersonalization : Personalization :=
  Zcash.Transaction.Digest.V5.domain "ZTxAuthIrnwdH_v6"

abbrev InputView := Zcash.Transaction.Transparent.Wire.InputView

/-- A transparent script is framed by its own canonical CompactSize, with no
input-count or sequence contribution. -/
def ScriptSigBytes (bytes : ByteArray) (input : InputView) (field : ByteArray) : Prop :=
  ∃ countBytes, CompactSizeBytes (input.scriptSig.extract bytes).size countBytes ∧
    OrderedJoin [countBytes, input.scriptSig.extract bytes] field

inductive ScriptSigFields (bytes : ByteArray) : List InputView → List ByteArray → Prop where
  | nil : ScriptSigFields bytes [] []
  | cons {input inputs field fields} : ScriptSigBytes bytes input field →
      ScriptSigFields bytes inputs fields → ScriptSigFields bytes (input :: inputs) (field :: fields)

def TransparentScriptsMessage (view : Zcash.Transaction.V6.View) (message : ByteArray) : Prop :=
  ∃ fields, ScriptSigFields view.bytes view.inputs fields ∧ OrderedJoin fields message

/-- V6 groups physical Sapling authorization categories, then appends the one
shared anchor exactly when the source contains one or more spends. -/
def SaplingAuthorizationMessage (view : Zcash.Transaction.V6.View) (message : ByteArray) : Prop :=
  OrderedJoin (view.sapling.spendProofs.map (·.extract view.bytes) ++
    view.sapling.spendAuthSigs.map (·.extract view.bytes) ++
      view.sapling.outputProofs.map (·.extract view.bytes) ++
        view.sapling.bindingSig.toList.map (·.extract view.bytes) ++
          (if view.sapling.spends = [] then [] else view.sapling.anchor.toList.map (fun anchor => anchor.1.toWireBytes))) message

/-- Each action pool excludes its action count and proof-length prefix; it puts
its own source anchor after binding signature. -/
def ActionAuthorizationMessage (bytes : ByteArray) (pool : Orchard.WireV5.View)
    (message : ByteArray) : Prop :=
  match pool.tail with
  | none => OrderedJoin [] message
  | some tail => OrderedJoin (tail.proof.extract bytes ::
      tail.actionSigs.map (·.extract bytes) ++ [tail.bindingSig.extract bytes, tail.anchor.toWireBytes]) message

def OrchardAuthorizationMessage (view : Zcash.Transaction.V6.View) (message : ByteArray) : Prop :=
  ActionAuthorizationMessage view.bytes view.orchard message

def IronwoodAuthorizationMessage (view : Zcash.Transaction.V6.View) (message : ByteArray) : Prop :=
  ActionAuthorizationMessage view.bytes view.ironwood message

/-- The V6 authorization root has exactly transparent, Sapling, Orchard, and
Ironwood children in that order. -/
def TreeSpec (view : Zcash.Transaction.V6.View) (root : Node) : Prop :=
  ∃ transparent sapling orchard ironwood,
    TransparentScriptsMessage view transparent ∧ SaplingAuthorizationMessage view sapling ∧
      OrchardAuthorizationMessage view orchard ∧ IronwoodAuthorizationMessage view ironwood ∧
        root = Node.parent .v6Auth
          (Zcash.Transaction.Digest.V5.branchDomain "ZTxAuthHash_" view.branchId)
          [ Node.leaf .v5AuthTransparent transparentPersonalization transparent
          , Node.leaf .v6AuthSapling saplingPersonalization sapling
          , Node.leaf .v6AuthOrchard orchardPersonalization orchard
          , Node.leaf .v6AuthIronwood ironwoodPersonalization ironwood ]

/-- Exact source plus the independent V6 authorization tree and interpreted
primitive result. -/
def DigestSpec (hash : Interpretation) (view : Zcash.Transaction.V6.View)
    (commitment : Commitment) : Prop :=
  Zcash.Transaction.V6.ViewWireSpec view.cursor view view.next ∧
    ∃ root, TreeSpec view root ∧ commitment.raw = Node.eval hash root

end Zcash.Transaction.AuthorizationCommitment.V6
