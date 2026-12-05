import Zcash.Transaction.AuthorizationCommitment.V6.Exec
import Zcash.Transaction.Identity.V6.Exec
import Zcash.Transaction.SignatureDigest.V6.Exec
import Zcash.Validation.Historical.MixedBlockCommitmentsStaged

namespace Tests.Zip229Mutations

open Zcash.Encoding.Fields (Cursor)
open Zcash.Transaction
open Zcash.Primitives.Blake2b256.Batch (Stage)

private abbrev Node := Digest.V5.Node
private def fill (n : Nat) (tag : UInt8) : ByteArray := ByteArray.mk (Array.replicate n tag)
private def word (n : Nat) (tag : UInt8) : ByteArray := ByteArray.mk (#[tag] ++ Array.replicate (n - 1) 0)

private def header : ByteArray :=
  ByteArray.mk #[6, 0, 0, 128, 152, 182, 132, 216, 91, 22, 165, 55,
    16, 0, 0, 0, 17, 0, 0, 0]

private def inputs : ByteArray :=
  ByteArray.mk #[2] ++ fill 32 0x11 ++ word 4 1 ++ ByteArray.mk #[1, 0x51] ++ word 4 2 ++
    fill 32 0x22 ++ word 4 3 ++ ByteArray.mk #[1, 0x52] ++ word 4 4

private def outputs : ByteArray :=
  ByteArray.mk #[2] ++ word 8 5 ++ ByteArray.mk #[1, 0x53] ++ word 8 6 ++ ByteArray.mk #[1, 0x54]

private def spend (cv nullifier rk : UInt8) := fill 32 cv ++ fill 32 nullifier ++ fill 32 rk
private def saplingOutput := fill 756 0x31
private def sapling : ByteArray :=
  ByteArray.mk #[2] ++ spend 0x21 0x22 0x23 ++ spend 0x24 0x25 0x26 ++ ByteArray.mk #[1] ++ saplingOutput ++
    word 8 7 ++ fill 32 0x61 ++ fill 192 0x62 ++ fill 192 0x63 ++ fill 64 0x64 ++ fill 64 0x65 ++
      fill 192 0x66 ++ fill 64 0x67

private def outputOnly : ByteArray :=
  header ++ ByteArray.mk #[0, 0, 0, 1] ++ saplingOutput ++ word 8 8 ++
    fill 192 0x68 ++ fill 64 0x69 ++ ByteArray.mk #[0, 0]

private def pool (flags balance action anchor proof sig bind : UInt8) : ByteArray :=
  ByteArray.mk #[1] ++ fill 820 action ++ ByteArray.mk #[flags] ++ word 8 balance ++ fill 32 anchor ++
    ByteArray.mk #[2, proof, proof] ++ fill 64 sig ++ fill 64 bind

private def orchard := pool 4 9 0x41 0x42 0x43 0x44 0x45
private def ironwood := pool 6 10 0x51 0x52 0x53 0x54 0x55
private def rich : ByteArray := header ++ inputs ++ outputs ++ sapling ++ orchard ++ ironwood
private def empty : ByteArray := header ++ ByteArray.mk #[0, 0, 0, 0, 0, 0]
private def onlyOneOutput : ByteArray :=
  header ++ inputs ++ ByteArray.mk #[1] ++ word 8 5 ++ ByteArray.mk #[1, 0x53, 0, 0, 0, 0]

private def checked (raw : ByteArray) (test : V6.View → Bool) : Bool :=
  match V6.decodeExact ⟨raw, 0, raw.size⟩ with
  | .error _ => false
  | .ok view => test view

private def stage : Node → Stage
  | .hash stage .. => stage

private def children : Node → List Node
  | .hash _ _ _ children _ => children

private def person : Node → ByteArray
  | .hash _ person .. => person.val

private def leading : Node → ByteArray
  | .hash _ _ leading _ _ => leading

private def suffix : Node → ByteArray
  | .hash _ _ _ _ suffix => suffix

private def previous : List SignatureDigest.V6.SpentOutput :=
  [⟨31, ByteArray.mk #[0x51]⟩,
   ⟨47, ByteArray.mk #[0xa9, 0x14] ++ fill 20 0x91 ++ ByteArray.mk #[0x87]⟩]

private def transparent (tag : Int) : SignatureDigest.V6.Context := ⟨.transparent 1 tag, previous⟩

private def zip229IdentityIronwood : Bool := checked empty fun view =>
  (children (Identity.V6.tree view)).map stage == [.v5Header, .v5Transparent, .v5Sapling, .v6Orchard, .v6Ironwood]
#guard zip229IdentityIronwood

private def zip229AuthIronwood : Bool := checked empty fun view =>
  (children (AuthorizationCommitment.V6.tree view)).map stage ==
    [.v5AuthTransparent, .v6AuthSapling, .v6AuthOrchard, .v6AuthIronwood]
#guard zip229AuthIronwood

private def zip229SignatureIronwood : Bool := checked rich fun view =>
  match SignatureDigest.V6.tree view (transparent 0x81) with
  | .ok tree => (children tree).map stage == [.v5Header, .v5TransparentSignature, .v5Sapling, .v6Orchard, .v6Ironwood]
  | .error _ => false
#guard zip229SignatureIronwood

private def zip229IronwoodCompactDomain : Bool := checked rich fun view =>
  match (children (Digest.V6.ironwoodNode view)).head? with
  | some node => stage node == .v6IronwoodCompact && person node == "ZTxIdIrnActCH_v6".toUTF8
  | none => false
#guard zip229IronwoodCompactDomain

private def zip229EmptyDomains : Bool := checked empty fun view =>
  let orchard := Digest.V6.orchardNode view
  let ironwood := Digest.V6.ironwoodNode view
  person orchard == "ZTxIdOrchardH_v6".toUTF8 && person ironwood == "ZTxIdIronwd_H_v6".toUTF8 &&
    (children orchard).isEmpty && (children ironwood).isEmpty && (leading orchard).isEmpty && (leading ironwood).isEmpty
#guard zip229EmptyDomains

private def zip229SpendFieldOrder : Bool := checked rich fun view =>
  match (children (Digest.V6.saplingSpendsNode view))[1]? with
  | some node => leading node == fill 32 0x21 ++ fill 32 0x23 ++ fill 32 0x24 ++ fill 32 0x26
  | none => false
#guard zip229SpendFieldOrder

private def zip229SaplingAnchorLast : Bool := checked rich fun view =>
  AuthorizationCommitment.V6.saplingAuthorizationMessage view ==
    fill 192 0x62 ++ fill 192 0x63 ++ fill 64 0x64 ++ fill 64 0x65 ++ fill 192 0x66 ++ fill 64 0x67 ++ fill 32 0x61
#guard zip229SaplingAnchorLast

private def zip229NoOutputOnlyAnchor : Bool := checked outputOnly fun view =>
  AuthorizationCommitment.V6.saplingAuthorizationMessage view == fill 192 0x68 ++ fill 64 0x69
#guard zip229NoOutputOnlyAnchor

private def zip229ActionAuthMessages : Bool := checked rich fun view =>
  AuthorizationCommitment.V6.orchardAuthorizationMessage view ==
    fill 2 0x43 ++ fill 64 0x44 ++ fill 64 0x45 ++ fill 32 0x42 &&
  AuthorizationCommitment.V6.ironwoodAuthorizationMessage view ==
    fill 2 0x53 ++ fill 64 0x54 ++ fill 64 0x55 ++ fill 32 0x52
#guard zip229ActionAuthMessages

private def zip229ActionFlags : Bool := checked rich fun view =>
  let orchard := Digest.V6.orchardNode view
  let ironwood := Digest.V6.ironwoodNode view
  (children orchard).length == 3 && (children ironwood).length == 3 &&
    suffix orchard == ByteArray.mk #[4] ++ word 8 9 && suffix ironwood == ByteArray.mk #[6] ++ word 8 10
#guard zip229ActionFlags

private def zip229KeepSequences : Bool := checked rich fun view =>
  let message := word 4 2 ++ word 4 4
  leading (SignatureDigest.V6.sequencesSignatureNode view 2) == message &&
    leading (SignatureDigest.V6.sequencesSignatureNode view 3) == message
#guard zip229KeepSequences

private def zip229OuterScript : Bool := checked rich fun view =>
  SignatureDigest.V6.selectedInputMessage view (transparent 1) 1 == some
    (fill 32 0x22 ++ word 4 3 ++ word 8 47 ++ ByteArray.mk #[23, 0xa9, 0x14] ++
      fill 20 0x91 ++ ByteArray.mk #[0x87] ++ word 4 4)
#guard zip229OuterScript

private def zip229WideHashType : Bool := checked rich fun view =>
  match SignatureDigest.V6.tree view (transparent 257) with
  | .error .hashType => true
  | _ => false
#guard zip229WideHashType

private def zip229RejectSingleWithoutOutput : Bool := checked onlyOneOutput fun view =>
  match SignatureDigest.V6.tree view (transparent 3), SignatureDigest.V6.tree view (transparent 0x83) with
  | .error .singleOutput, .error .singleOutput => true
  | _, _ => false
#guard zip229RejectSingleWithoutOutput

/-- A late V6 after two valid earlier formats never reaches either primitive
of the existing mixed V1–V5 commitment executor. -/
private def zip229WholeBlockStillRefuses : Bool := Id.run do
  let v1 := ByteArray.mk #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  let v5 := ByteArray.mk #[5, 0, 0, 128, 10, 39, 167, 38, 91, 22, 165, 55] ++ fill 13 0
  let raw := fill 141 0 ++ ByteArray.mk #[3] ++ v1 ++ v5 ++ empty
  let observe {α β : Type} (_ : List α) : StateM Nat (List β) := do
    modify Nat.succ
    pure []
  let (result, calls) :=
    (Zcash.Validation.Historical.MixedBlockCommitments.Staged.decodeExactM
      observe observe 229 ⟨raw, 0, raw.size⟩).run 0
  return match result with
    | .error (.projection (.unsupportedV6 2)) => calls == 0
    | _ => false
#guard zip229WholeBlockStillRefuses

end Tests.Zip229Mutations
