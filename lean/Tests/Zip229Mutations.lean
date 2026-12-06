import Zcash.Transaction.AuthorizationCommitment.V6.Exec
import Zcash.Transaction.Identity.V6.Exec
import Zcash.Transaction.SignatureDigest.V6.Exec
import Zcash.Transaction.Digest.V6.Properties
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

/-- A distinct ordinary input inserted ahead of both original inputs for the
ANYONECANPAY ordinal-transport case. -/
private def insertedInput : ByteArray :=
  fill 32 0x33 ++ word 4 5 ++ ByteArray.mk #[1, 0x53] ++ word 4 6

private def inputsWithInserted : ByteArray :=
  ByteArray.mk #[3] ++ insertedInput ++ fill 32 0x11 ++ word 4 1 ++ ByteArray.mk #[1, 0x51] ++ word 4 2 ++
    fill 32 0x22 ++ word 4 3 ++ ByteArray.mk #[1, 0x52] ++ word 4 4

private def outputs : ByteArray :=
  ByteArray.mk #[2] ++ word 8 5 ++ ByteArray.mk #[1, 0x53] ++ word 8 6 ++ ByteArray.mk #[1, 0x54]

private def noneEditedOutputs : ByteArray :=
  ByteArray.mk #[2] ++ word 8 5 ++ ByteArray.mk #[1, 0x53] ++ word 8 6 ++ ByteArray.mk #[1, 0x55]

private def singleEditedOutputs : ByteArray :=
  ByteArray.mk #[2] ++ word 8 5 ++ ByteArray.mk #[1, 0x56] ++ word 8 6 ++ ByteArray.mk #[1, 0x54]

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

private def richNoneEditedOutput : ByteArray :=
  header ++ inputs ++ noneEditedOutputs ++ sapling ++ orchard ++ ironwood

private def richSingleNonselectedEditedOutput : ByteArray :=
  header ++ inputs ++ singleEditedOutputs ++ sapling ++ orchard ++ ironwood

private def richAnyoneCanPayInsertedInput : ByteArray :=
  header ++ inputsWithInserted ++ outputs ++ sapling ++ orchard ++ ironwood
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

private def transparentAt (index : Nat) (tag : Int)
    (outputs : List SignatureDigest.V6.SpentOutput) : SignatureDigest.V6.Context :=
  ⟨.transparent index tag, outputs⟩

private def transparent (tag : Int) : SignatureDigest.V6.Context :=
  transparentAt 1 tag previous

private def insertedPrevious : List SignatureDigest.V6.SpentOutput :=
  ⟨59, ByteArray.mk #[0x53]⟩ :: previous

private def noneEditedContext : SignatureDigest.V6.Context := transparent 0x02
private def singleNonselectedEditedContext : SignatureDigest.V6.Context := transparent 0x03
private def anyoneCanPayLeftContext : SignatureDigest.V6.Context := transparent 0x81
private def anyoneCanPayRightContext : SignatureDigest.V6.Context :=
  transparentAt 2 0x81 insertedPrevious

/- Compare the checked trees themselves so an unchanged digest width or a
collision in a fixture hash cannot hide a new mode dependency. -/
mutual
  private def sameModeTree (left right : Node) : Bool :=
    match left, right with
    | .hash ls lp lm lc lt, .hash rs rp rm rc rt =>
      ls == rs && lp.val == rp.val && lm == rm && lt == rt && sameModeChildren lc rc
  termination_by structural left

  private def sameModeChildren (left right : List Node) : Bool :=
    match left, right with
    | [], [] => true
    | l :: ls, r :: rs => sameModeTree l r && sameModeChildren ls rs
    | _, _ => false
  termination_by structural left
end

private def equalCheckedModeTrees (left right : V6.View)
    (leftContext rightContext : SignatureDigest.V6.Context) : Bool :=
  match SignatureDigest.V6.tree left leftContext, SignatureDigest.V6.tree right rightContext with
  | .ok leftTree, .ok rightTree => sameModeTree leftTree rightTree
  | _, _ => false

private def contextAccepted (view : V6.View) (context : SignatureDigest.V6.Context) : Bool :=
  match SignatureDigest.V6.checkContext view context with
  | .ok () => true
  | .error _ => false

/-- The directly executable fields of `RawModeAgreement.ordinal.selected`. -/
private def transportedSelected (left right : V6.View)
    (leftContext rightContext : SignatureDigest.V6.Context)
    (leftIndex rightIndex : Nat) : Bool :=
  decide ((SignatureDigest.V6.inputEffects left)[leftIndex]? =
    (SignatureDigest.V6.inputEffects right)[rightIndex]?) &&
    decide (leftContext.previousOutputs[leftIndex]? = rightContext.previousOutputs[rightIndex]?)

/-- NONE and SINGLE retain both aggregate input effects and the complete
resolved-output vector. -/
private def sameNonAnyoneCanPayAggregates (left right : V6.View)
    (leftContext rightContext : SignatureDigest.V6.Context) : Bool :=
  decide (SignatureDigest.V6.inputEffects left = SignatureDigest.V6.inputEffects right) &&
    decide (leftContext.previousOutputs = rightContext.previousOutputs)

private theorem noneModeSourceApplication (hash : Zcash.Primitives.Blake2b256.Interpretation)
    {lc ln rc rn : Cursor} {left right : V6.View}
    {leftContext rightContext : SignatureDigest.V6.Context}
    (leftWire : V6.ViewWireSpec lc left ln) (rightWire : V6.ViewWireSpec rc right rn)
    (leftValid : SignatureDigest.V6.ContextValid left leftContext)
    (rightValid : SignatureDigest.V6.ContextValid right rightContext)
    (same : Digest.V6.Fields.OriginalHeaderShieldedEffectAgreement left right)
    (agreement : SignatureDigest.V6.RawModeAgreement left right leftContext rightContext 1 1 0x02) :
    SignatureDigest.V6.digest hash left leftContext =
      SignatureDigest.V6.digest hash right rightContext :=
  Digest.V6.Fields.signature_eq_of_originalHeaderShieldedEffectAgreement_mode hash
    leftWire rightWire leftValid rightValid same (Or.inl (by decide)) agreement

private theorem singleModeSourceApplication (hash : Zcash.Primitives.Blake2b256.Interpretation)
    {lc ln rc rn : Cursor} {left right : V6.View}
    {leftContext rightContext : SignatureDigest.V6.Context}
    (leftWire : V6.ViewWireSpec lc left ln) (rightWire : V6.ViewWireSpec rc right rn)
    (leftValid : SignatureDigest.V6.ContextValid left leftContext)
    (rightValid : SignatureDigest.V6.ContextValid right rightContext)
    (same : Digest.V6.Fields.OriginalHeaderShieldedEffectAgreement left right)
    (agreement : SignatureDigest.V6.RawModeAgreement left right leftContext rightContext 1 1 0x03) :
    SignatureDigest.V6.digest hash left leftContext =
      SignatureDigest.V6.digest hash right rightContext :=
  Digest.V6.Fields.signature_eq_of_originalHeaderShieldedEffectAgreement_mode hash
    leftWire rightWire leftValid rightValid same (Or.inr (Or.inl (by decide))) agreement

private theorem anyoneCanPayModeSourceApplication (hash : Zcash.Primitives.Blake2b256.Interpretation)
    {lc ln rc rn : Cursor} {left right : V6.View}
    {leftContext rightContext : SignatureDigest.V6.Context}
    (leftWire : V6.ViewWireSpec lc left ln) (rightWire : V6.ViewWireSpec rc right rn)
    (leftValid : SignatureDigest.V6.ContextValid left leftContext)
    (rightValid : SignatureDigest.V6.ContextValid right rightContext)
    (same : Digest.V6.Fields.OriginalHeaderShieldedEffectAgreement left right)
    (agreement : SignatureDigest.V6.RawModeAgreement left right leftContext rightContext 1 2 0x81) :
    SignatureDigest.V6.digest hash left leftContext =
      SignatureDigest.V6.digest hash right rightContext :=
  Digest.V6.Fields.signature_eq_of_originalHeaderShieldedEffectAgreement_mode hash
    leftWire rightWire leftValid rightValid same (Or.inr (Or.inr (by decide))) agreement

/-- NONE ignores a changed transparent output while all original header and
shielded source effects remain fixed. -/
private def zip229NoneEditedOutputMode : Bool :=
  match V6.decodeExact ⟨rich, 0, rich.size⟩, V6.decodeExact ⟨richNoneEditedOutput, 0, richNoneEditedOutput.size⟩ with
  | .ok left, .ok right =>
      decide (Digest.V6.Fields.OriginalHeaderShieldedEffectAgreement left right) &&
        !(decide (Digest.V6.Fields.effectPayload left = Digest.V6.Fields.effectPayload right)) &&
          contextAccepted left noneEditedContext &&
            contextAccepted right noneEditedContext &&
              SignatureDigest.V6.isCoinbase left == false &&
                SignatureDigest.V6.isCoinbase right == false &&
                  !left.inputs.isEmpty && !right.inputs.isEmpty &&
                    sameNonAnyoneCanPayAggregates left right noneEditedContext noneEditedContext &&
                      transportedSelected left right noneEditedContext noneEditedContext 1 1 &&
                        equalCheckedModeTrees left right noneEditedContext noneEditedContext
  | _, _ => false
#guard zip229NoneEditedOutputMode

/-- SINGLE keeps its selected output at ordinal one while a different output
is edited. -/
private def zip229SingleNonselectedEditedOutputMode : Bool :=
  match V6.decodeExact ⟨rich, 0, rich.size⟩,
      V6.decodeExact ⟨richSingleNonselectedEditedOutput, 0, richSingleNonselectedEditedOutput.size⟩ with
  | .ok left, .ok right =>
      decide (Digest.V6.Fields.OriginalHeaderShieldedEffectAgreement left right) &&
        !(decide (Digest.V6.Fields.effectPayload left = Digest.V6.Fields.effectPayload right)) &&
          contextAccepted left singleNonselectedEditedContext &&
            contextAccepted right singleNonselectedEditedContext &&
              SignatureDigest.V6.isCoinbase left == false &&
                SignatureDigest.V6.isCoinbase right == false &&
                  !left.inputs.isEmpty && !right.inputs.isEmpty &&
                    sameNonAnyoneCanPayAggregates left right
                      singleNonselectedEditedContext singleNonselectedEditedContext &&
                      transportedSelected left right
                        singleNonselectedEditedContext singleNonselectedEditedContext 1 1 &&
                        decide ((SignatureDigest.V6.outputEffects left)[1]? =
                          (SignatureDigest.V6.outputEffects right)[1]?) &&
                          equalCheckedModeTrees left right
                            singleNonselectedEditedContext singleNonselectedEditedContext
  | _, _ => false
#guard zip229SingleNonselectedEditedOutputMode

/-- ANYONECANPAY ALL transports the selected original second input to ordinal
two after insertion, while both complete resolved-output vectors are checked. -/
private def zip229AnyoneCanPayInsertedInputMode : Bool :=
  match V6.decodeExact ⟨rich, 0, rich.size⟩,
      V6.decodeExact ⟨richAnyoneCanPayInsertedInput, 0, richAnyoneCanPayInsertedInput.size⟩ with
  | .ok left, .ok right =>
      decide (Digest.V6.Fields.OriginalHeaderShieldedEffectAgreement left right) &&
        !(decide (Digest.V6.Fields.effectPayload left = Digest.V6.Fields.effectPayload right)) &&
          contextAccepted left anyoneCanPayLeftContext &&
            contextAccepted right anyoneCanPayRightContext &&
              SignatureDigest.V6.isCoinbase left == false &&
                SignatureDigest.V6.isCoinbase right == false &&
                  !left.inputs.isEmpty && !right.inputs.isEmpty &&
                    left.inputs.length == 2 && right.inputs.length == 3 &&
                      anyoneCanPayRightContext.previousOutputs.length == 3 &&
                        transportedSelected left right
                          anyoneCanPayLeftContext anyoneCanPayRightContext 1 2 &&
                          decide (SignatureDigest.V6.outputEffects left =
                            SignatureDigest.V6.outputEffects right) &&
                            equalCheckedModeTrees left right
                              anyoneCanPayLeftContext anyoneCanPayRightContext
  | _, _ => false
#guard zip229AnyoneCanPayInsertedInputMode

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

/-- A valid late V6 is retained through actual source-bound construction with
its computed authorization role, rather than being treated as an unsupported
tail occurrence. -/
private def zip229WholeBlockRetainsFinalV6 : Bool :=
  let v1 := ByteArray.mk #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  let v5 := ByteArray.mk #[5, 0, 0, 128, 10, 39, 167, 38, 91, 22, 165, 55] ++ fill 13 0
  let raw := fill 140 0 ++ ByteArray.mk #[0, 3] ++ v1 ++ v5 ++ rich
  let sha : Zcash.Primitives.Sha256.Interpretation := fun _ =>
    ⟨fill 32 0x19, by simp only [fill, ByteArray.size, Array.size_replicate]⟩
  let blake : Zcash.Primitives.Blake2b256.Interpretation := fun _ _ =>
    ⟨fill 32 0x29, by simp only [fill, ByteArray.size, Array.size_replicate]⟩
  match Zcash.Validation.Historical.MixedBlockCommitments.decodeExact sha blake
      ⟨raw, 0, raw.size⟩ with
  | .ok result =>
      match result.projection.block.transactions, result.projection.authorizationLeaves with
      | [preV5, v5Transaction, v6Transaction], [preV5Authorization, v5Authorization, v6Authorization] =>
          preV5.version == 1 && preV5.authDigest.isNone &&
            v5Transaction.version == 5 && v5Transaction.authDigest == some v5Authorization &&
              v6Transaction.version == 6 && v6Transaction.authDigest == some v6Authorization &&
                v6Transaction.orchard.isSome && v6Transaction.ironwood.isSome &&
                  preV5Authorization == Zcash.Commitments.AuthorizationMerkle.preV5Leaf &&
                    v5Authorization != preV5Authorization && v6Authorization != preV5Authorization
      | _, _ => false
  | .error _ => false

#guard zip229WholeBlockRetainsFinalV6

/-- A malformed final V6 fails complete preflight before either primitive
exchange can be reached. -/
private def zip229LateMalformedV6NoExchange : Bool := Id.run do
  let v1 := ByteArray.mk #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  let v5 := ByteArray.mk #[5, 0, 0, 128, 10, 39, 167, 38, 91, 22, 165, 55] ++ fill 13 0
  let raw := fill 140 0 ++ ByteArray.mk #[0, 3] ++ v1 ++ v5 ++ header
  let observe {α β : Type} (_ : List α) : StateM Nat (List β) := do
    modify Nat.succ
    pure []
  let (result, calls) :=
    (Zcash.Validation.Historical.MixedBlockCommitments.Staged.decodeExactM
      observe observe 229 ⟨raw, 0, raw.size⟩).run 0
  return match result with
    | .error (.projection (.wire _)) => calls == 0
    | _ => false

#guard zip229LateMalformedV6NoExchange

/-- A syntactically valid final V6 whose historical DTO cannot retain its
Orchard flags also fails before either primitive exchange. -/
private def zip229LateV6AdmissionNoExchange : Bool := Id.run do
  let v1 := ByteArray.mk #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  let v5 := ByteArray.mk #[5, 0, 0, 128, 10, 39, 167, 38, 91, 22, 165, 55] ++ fill 13 0
  let invalid := header ++ inputs ++ outputs ++ sapling ++ pool 8 9 0x41 0x42 0x43 0x44 0x45 ++ ironwood
  let raw := fill 140 0 ++ ByteArray.mk #[0, 3] ++ v1 ++ v5 ++ invalid
  let observe {α β : Type} (_ : List α) : StateM Nat (List β) := do
    modify Nat.succ
    pure []
  let (result, calls) :=
    (Zcash.Validation.Historical.MixedBlockCommitments.Staged.decodeExactM
      observe observe 229 ⟨raw, 0, raw.size⟩).run 0
  return match result with
    | .error (.projection (.v6Admission 2 .orchardFlags)) => calls == 0
    | _ => false

#guard zip229LateV6AdmissionNoExchange

end Tests.Zip229Mutations
