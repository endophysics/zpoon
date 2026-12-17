module

import Zcash.Transaction.V6.Exec
import Zcash.Validation.Historical.MixedBlockProjectionExec
import Zcash.Validation.Historical.V6ProjectionSpec
meta import Zcash.Transaction.V6.Exec
meta import Zcash.Validation.Historical.MixedBlockProjectionExec
meta import Zcash.Validation.Historical.V6ProjectionSpec

namespace Tests.WireV6Mutations

open Zcash.Encoding.Fields
open Zcash.Transaction
open Zcash.Validation.Historical
open Zcash.Validation.Historical.MixedBlockProjection

private def fill (size : Nat) (byte : UInt8) : ByteArray := ⟨Array.replicate size byte⟩

/-- The V6 header words are deliberately distinct and source-authored. -/
private def common : ByteArray :=
  ByteArray.mk #[6, 0, 0, 0x80, 0x98, 0xb6, 0x84, 0xd8,
    0xdd, 0xcc, 0xbb, 0xaa, 0x40, 0x30, 0x20, 0x10, 0x80, 0x70, 0x60, 0x50]

private def empty : ByteArray := common ++ ByteArray.mk #[0, 0, 0, 0, 0, 0]


private def component (action flags anchor proof signature binding : UInt8) : ByteArray :=
  ByteArray.mk #[1] ++ fill 820 action ++ ByteArray.mk #[flags] ++ fill 8 0 ++
    fill 32 anchor ++ ByteArray.mk #[1, proof] ++ fill 64 signature ++ fill 64 binding

private def componentWithBalance (action flags balance anchor proof signature binding : UInt8) : ByteArray :=
  ByteArray.mk #[1] ++ fill 820 action ++
    ByteArray.mk #[flags, balance, 0, 0, 0, 0, 0, 0, 0] ++
      fill 32 anchor ++ ByteArray.mk #[1, proof] ++ fill 64 signature ++ fill 64 binding

private def componentWithTwoByteProof (action flags anchor proofFirst proofSecond signature binding : UInt8) :
    ByteArray :=
  ByteArray.mk #[1] ++ fill 820 action ++ ByteArray.mk #[flags] ++ fill 8 0 ++
    fill 32 anchor ++ ByteArray.mk #[2, proofFirst, proofSecond] ++
      fill 64 signature ++ fill 64 binding

private def componentWithThreeByteProof (action flags anchor proofFirst proofSecond proofThird signature binding :
    UInt8) : ByteArray :=
  ByteArray.mk #[1] ++ fill 820 action ++ ByteArray.mk #[flags] ++ fill 8 0 ++
    fill 32 anchor ++ ByteArray.mk #[3, proofFirst, proofSecond, proofThird] ++
      fill 64 signature ++ fill 64 binding

private def transparentOutput (value script : UInt8) : ByteArray :=
  ByteArray.mk #[value, 0, 0, 0, 0, 0, 0, 0, 1, script]

private def saplingOutput (marker : UInt8) : ByteArray :=
  fill 32 marker ++ fill 32 marker ++ fill 32 marker ++ fill 580 marker ++ fill 80 marker

/-- Equal-width components must remain distinguished by their original bytes. -/
private def separatePools : ByteArray :=
  common ++ ByteArray.mk #[0, 0, 0, 0] ++
    component 0x21 0x07 0x22 0x23 0x24 0x25 ++
      component 0x61 0x07 0x62 0x63 0x64 0x65

private def saplingBalanceRecord : ByteArray :=
  common ++ ByteArray.mk #[0, 0, 0, 1] ++ saplingOutput 0x41 ++
    ByteArray.mk #[5, 0, 0, 0, 0, 0, 0, 0] ++ fill 192 0x51 ++ fill 64 0x61 ++
      ByteArray.mk #[0, 0]

private def transparentOrderRecord : ByteArray :=
  common ++ ByteArray.mk #[0, 2] ++ transparentOutput 3 0x31 ++ transparentOutput 7 0x71 ++
    ByteArray.mk #[0, 0, 0, 0]

private def distinctPoolPayloads : ByteArray :=
  common ++ ByteArray.mk #[0, 0, 0, 0] ++
    componentWithBalance 0x21 0x07 9 0x22 0x44 0x24 0x25 ++
      componentWithBalance 0x61 0x07 13 0x62 0x44 0x64 0x65

private def ironwoodBudgetRecord : ByteArray :=
  common ++ ByteArray.mk #[0, 0, 0, 0, 0] ++
    componentWithTwoByteProof 0x41 0x07 0x42 0x43 0x44 0x45 0x46

private def ironwoodBudget : V6.Budget :=
  { inputs := 10
    outputs := 10
    spends := 10
    saplingOutputs := 10
    actions := 10
    orchardProofBytes := 10
    ironwoodActions := 1
    ironwoodProofBytes := 2 }

private def crossPoolProofBudgetRecord : ByteArray :=
  common ++ ByteArray.mk #[0, 0, 0, 0] ++
    componentWithTwoByteProof 0x51 0x07 0x52 0x53 0x54 0x55 0x56 ++
      componentWithThreeByteProof 0x61 0x07 0x62 0x63 0x64 0x65 0x66 0x67

private def crossPoolProofBudget : V6.Budget :=
  { inputs := 10
    outputs := 10
    spends := 10
    saplingOutputs := 10
    actions := 1
    orchardProofBytes := 2
    ironwoodActions := 3
    ironwoodProofBytes := 3 }

private def read (bytes : ByteArray) : Except V6.Error V6.View :=
  V6.decodeExact ⟨bytes, 0, bytes.size⟩

private def roles : V6Projection.Roles :=
  { transactionId := fun _ _ => 0
    authorizationDigest := fun _ _ => 0 }

private def assembled (bytes : ByteArray) : Option Zcash.Validation.Historical.Transaction :=
  match read bytes with
  | .error _ => none
  | .ok view =>
      let body := V6Projection.fields view
      match V6Projection.checkAdmission body with
      | .error _ => none
      | .ok admission =>
          some (V6Projection.assemble roles (V6Projection.Scope.ofView 0 view) body admission.down
            ⟨rfl, rfl, rfl⟩)

/-- A V6 front uses its actual three common words, not a symmetric fixture. -/
private def v6WordOrder : Bool :=
  match read empty with
  | .error _ => false
  | .ok view =>
      view.branchId == 0xaabbccdd && view.lockTime == 0x10203040 &&
        view.expiryHeight == 0x50607080 && V6.encode view.materialize == some empty

#guard v6WordOrder

/-- The two physical pools retain independent proof caps under an explicit
budget where only their proof-byte limits differ. -/
private def v6CrossPoolProofBudgetAssociation : Bool :=
  match V6.decodeExactWithBudget crossPoolProofBudget
      ⟨crossPoolProofBudgetRecord, 0, crossPoolProofBudgetRecord.size⟩ with
  | .error _ => false
  | .ok _ => true

#guard v6CrossPoolProofBudgetAssociation


/-- The public Ironwood action and proof caps must remain associated with their
respective physical resources under explicit, non-default limits. -/
private def v6IronwoodBudgetAssociation : Bool :=
  match V6.decodeExactWithBudget ironwoodBudget
      ⟨ironwoodBudgetRecord, 0, ironwoodBudgetRecord.size⟩ with
  | .error _ => false
  | .ok _ => true

#guard v6IronwoodBudgetAssociation

private def firstActionByte (bytes : ByteArray) (component : Zcash.Pools.Orchard.WireV5.View) :
    Option UInt8 :=
  component.actions.head?.bind fun action => bytes[action.span.start]?

/-- The projection consumer observes distinct, equal-width Orchard and Ironwood
components instead of accepting a shared view under two names. -/
private def v6SeparatePools : Bool :=
  match read separatePools with
  | .error _ => false
  | .ok view =>
      let body := V6Projection.fields view
      firstActionByte separatePools body.orchard == some 0x21 &&
        firstActionByte separatePools body.ironwood == some 0x61 &&
          body.orchard.actions.length == 1 && body.ironwood.actions.length == 1 &&
            V6.encode view.materialize == some separatePools

#guard v6SeparatePools

/-- This checks the returned historical record, not the pre-assembly body. -/
private def v6AssembledSaplingBalance : Bool :=
  match assembled saplingBalanceRecord with
  | none => false
  | some transaction => transaction.saplingBalance == 5

#guard v6AssembledSaplingBalance

/-- Two represented transparent outputs retain their source order in the
assembled historical record. -/
private def v6AssembledTransparentOrder : Bool :=
  match assembled transparentOrderRecord with
  | none => false
  | some transaction => transaction.outputs.map (·.value) == [3, 7]

#guard v6AssembledTransparentOrder

/-- Equal Action counts and proof lengths cannot hide a substituted pool
payload in the returned historical record. -/
private def v6AssembledPoolPayloads : Bool :=
  match assembled distinctPoolPayloads with
  | some transaction =>
      match transaction.orchard, transaction.ironwood with
      | some orchard, some ironwood =>
          orchard.actions.length == 1 && ironwood.actions.length == 1 &&
            orchard.proofLength == 1 && ironwood.proofLength == 1 &&
              orchard.valueBalance != 0 && ironwood.valueBalance != 0 &&
                orchard.valueBalance != ironwood.valueBalance &&
                  orchard.anchor != ironwood.anchor && orchard.actions != ironwood.actions
      | _, _ => false
  | none => false

#guard v6AssembledPoolPayloads

/-- Bit two belongs to each physical component independently. Both bits are set
so this fixture remains orthogonal to the pool-substitution witness. -/
private def v6IronwoodCrossAddress : Bool :=
  match read separatePools with
  | .error _ => false
  | .ok view =>
      let body := V6Projection.fields view
      body.orchardBundle.map (·.enableCrossAddress) == some true &&
        body.ironwoodBundle.map (·.enableCrossAddress) == some true

#guard v6IronwoodCrossAddress

/-- The byte after the five preceding count prefixes is a valid Ironwood zero
count, but it lies outside the selected interval. It cannot rescue truncation. -/
private def v6MandatoryIronwoodCount : Bool :=
  let withoutIronwoodCount := common ++ ByteArray.mk #[0, 0, 0, 0, 0]
  let source := withoutIronwoodCount ++ ByteArray.mk #[0]
  match V6.decodeExact ⟨source, 0, withoutIronwoodCount.size⟩ with
  | .error _ => true
  | .ok _ => false

#guard v6MandatoryIronwoodCount

private def v1 : ByteArray := ByteArray.mk #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def blockBytes : ByteArray := fill 140 0 ++ ByteArray.mk #[0, 2] ++ v1 ++ empty
private def blockCursor : Cursor := ⟨blockBytes, 0, blockBytes.size⟩

/-- Planning and projection retain the actual final V6 occurrence and install
the two ZIP 229 roles, rather than rejecting or silently dropping it. -/
private def v6LateV6Retained : Bool :=
  let sha : Zcash.Primitives.Sha256.Interpretation := fun _ =>
    ⟨fill 32 0x19, by simp only [fill, ByteArray.size, Array.size_replicate]⟩
  let blake : Zcash.Primitives.Blake2b256.Interpretation := fun _ _ =>
    ⟨fill 32 0x29, by simp only [fill, ByteArray.size, Array.size_replicate]⟩
  match planExact blockCursor with
  | .error _ => false
  | .ok plan =>
      match plan.transactions, projectTransactions sha blake 0 plan.transactions with
      | [.preV5 _ _ _, .v6 view _], [_, transaction] =>
          transaction.version == 6 &&
            transaction.hash == V6ComputedProjection.hash32
              (Zcash.Transaction.Identity.V6.digest blake view).raw &&
              transaction.authDigest == some (V6ComputedProjection.hash32
                (Zcash.Transaction.AuthorizationCommitment.V6.digest blake view).raw)
      | _, _ => false

#guard v6LateV6Retained

end Tests.WireV6Mutations
