import Zcash.Runtime.Historical.Protocol
import Tests.HistoricalGenesisFixtures
import Zcash.Validation.Historical.MixedBlockValidationExec

namespace Tests.MixedBlockMutations

open Zcash.Encoding.Fields
open Zcash.Types
open Zcash.Primitives.Historical
open Zcash.Network.Historical
open Zcash.Upgrades.Historical
open Zcash.Validation.Historical
open Zcash.Validation.Historical.MixedBlockProjection
open Zcash.Validation.Historical.MixedBlockCommitments
open Zcash.Validation.Historical.MixedBlockValidation
open Tests.HistoricalGenesisFixtures

private def fill (size : Nat) (byte : UInt8) : ByteArray := ⟨Array.replicate size byte⟩

private def score (bytes : ByteArray) : Nat :=
  bytes.data.foldl (fun total byte => (total * 17 + byte.toNat) % 251) 0

/-- A deliberately nonconstant primitive interpretation for small semantic
controls.  It is not a cryptographic implementation. -/
private def fakeBlake : Zcash.Primitives.Blake2b256.Interpretation := fun person message =>
  ⟨⟨Array.replicate 32 (UInt8.ofNat ((score person.1 + score message) % 256))⟩,
    by simp only [ByteArray.size, Array.size_replicate]⟩

private def fakeSha : Zcash.Primitives.Sha256.Interpretation := fun message =>
  ⟨⟨Array.replicate 32 (UInt8.ofNat (score message % 256))⟩,
    by simp only [ByteArray.size, Array.size_replicate]⟩

private def hash (byte : UInt8) : Hash32 :=
  Hash32.ofWireBytes32 (fill 32 byte) (by simp only [fill, ByteArray.size, Array.size_replicate])

private def header : ByteArray := fill 140 0 ++ ByteArray.mk #[0]
private def v1 : ByteArray := ByteArray.mk #[1, 0, 0, 0, 0, 0, 1, 0, 0, 0]
private def v5 : ByteArray :=
  ByteArray.mk #[5, 0, 0, 0x80, 0x0a, 0x27, 0xa7, 0x26, 0xb4, 0xd0, 0xd6, 0xc2,
    0x21, 0x43, 0x65, 0x87, 0x78, 0x56, 0x34, 0x12, 0, 0, 0, 0, 0]
private def source : ByteArray := header ++ ByteArray.mk #[2] ++ v1 ++ v5
private def cursor : Cursor := ⟨source, 0, source.size⟩
private def fingerprintBytes : ByteArray :=
  ByteArray.mk #[0x00, 0x12, 0x34, 0x56, 0x78, 0x9a, 0xbc, 0xde,
    0xf0, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77,
    0x88, 0x99, 0xaa, 0xbb, 0xcc, 0xdd, 0xee, 0xff,
    0x10, 0x20, 0x30, 0x40, 0x50, 0x60, 0x70, 0x80]

private def headerFirstBytes : ByteArray :=
  ByteArray.mk #[0x7f, 0x61, 0x52, 0x43, 0x34, 0x25, 0x16, 0x07,
    0xf8, 0xe9, 0xda, 0xcb, 0xbc, 0xad, 0x9e, 0x8f,
    0x70, 0x61, 0x52, 0x43, 0x34, 0x25, 0x16, 0x07,
    0xf8, 0xe9, 0xda, 0xcb, 0xbc, 0xad, 0x9e, 0x8f]

private def headerDigestBytes : ByteArray :=
  ByteArray.mk #[0x00, 0xfe, 0xdc, 0xba, 0x98, 0x76, 0x54, 0x32,
    0x10, 0x01, 0x23, 0x45, 0x67, 0x89, 0xab, 0xcd,
    0xef, 0x55, 0xaa, 0x33, 0xcc, 0x77, 0x88, 0x44,
    0x22, 0x11, 0x66, 0x99, 0xbb, 0xdd, 0xee, 0xf0]

private def recordSha : Zcash.Primitives.Sha256.Interpretation := fun message =>
  if message = source then ⟨fingerprintBytes, by decide⟩
  else if message = header then ⟨headerFirstBytes, by decide⟩
  else if message = headerFirstBytes then ⟨headerDigestBytes, by decide⟩
  else fakeSha message

/-- The source-bound record keeps raw-SHA fingerprint order distinct from the
ordinary SHA256d header identity order, including leading zeroes. -/
private def recordFingerprintLiteral : Bool :=
  match Zcash.Validation.Historical.MixedBlockProjection.decodeExact recordSha fakeBlake cursor with
  | .error _ => false
  | .ok projection =>
      let serialized := Zcash.Runtime.Historical.Protocol.encodeBlockProjection projection.block
      match serialized.getObj? with
      | .error _ => false
      | .ok fields =>
          projection.block.rawSha256.toWireBytes == ByteArray.mk fingerprintBytes.data.reverse &&
            projection.block.rawSha256.displayHex ==
              "00123456789abcdef0112233445566778899aabbccddeeff1020304050607080" &&
            projection.block.hash.toWireBytes == ByteArray.mk headerDigestBytes.data &&
              projection.block.hash.displayHex ==
                "f0eeddbb99661122448877cc33aa55efcdab89674523011032547698badcfe00" &&
              fields.get? "rawSha256" == some (.str
                "00123456789abcdef0112233445566778899aabbccddeeff1020304050607080") &&
                fields.get? "hash" == some (.str
                  "f0eeddbb99661122448877cc33aa55efcdab89674523011032547698badcfe00")

#guard recordFingerprintLiteral

/-- The V5 historical DTO's TxID is not its authorizing-data commitment.  The
mixed projection entrypoint is used so this reaches the production dispatch. -/
private def v5IdentityLiteral : Bool :=
  match Zcash.Transaction.V5.decodeExact ⟨v5, 0, v5.size⟩ with
  | .error _ => false
  | .ok view =>
      match Zcash.Validation.Historical.V5ComputedProjection.checkAdmission
          (Zcash.Validation.Historical.V5Projection.fields view) with
      | .error _ => false
      | .ok admission =>
          let transaction := projectTransaction fakeSha fakeBlake 1 (.v5 view admission.down)
          transaction.authDigest.isSome &&
            transaction.hash != transaction.authDigest.getD Hash32.zero &&
            transaction.hash == Zcash.Validation.Historical.V5ComputedProjection.digestHash32
              (Zcash.Transaction.Identity.V5.digest fakeBlake view).raw

#guard v5IdentityLiteral

/-- Ordered source occurrences are not replaceable by a neighbouring planned
occurrence, even when both are individually valid. -/
private def occurrenceAssociationLiteral : Bool :=
  match planExact cursor with
  | .error _ => false
  | .ok plan =>
      let transactions := projectTransactions fakeSha fakeBlake 0 plan.transactions
      transactions.map (·.version) == [1, 5] &&
        transactions.length == plan.view.transactions.length

#guard occurrenceAssociationLiteral

private def manualAuthorizationParent (left right : Hash32) : Hash32 :=
  Zcash.Commitments.AuthorizationMerkle.digestHash
    (fakeBlake Zcash.Commitments.AuthorizationMerkle.parentPersonalization
      (left.toWireBytes ++ right.toWireBytes))

/-- This literal independently expands the three-leaf tree.  In particular,
its fourth leaf is the zero digest, not the pre-V5 all-ones contribution. -/
private def authorizationPaddingLiteral : Bool :=
  let a := hash 0x11
  let b := hash 0x22
  let c := hash 0x33
  let expected := manualAuthorizationParent (manualAuthorizationParent a b)
    (manualAuthorizationParent c Hash32.zero)
  let wrong := manualAuthorizationParent (manualAuthorizationParent a b)
    (manualAuthorizationParent c (hash 0xff))
  expected != wrong &&
    (match Zcash.Commitments.AuthorizationMerkle.reduce fakeBlake [a, b, c] 8 with
    | .ok actual => actual == expected
    | .error _ => false)

#guard authorizationPaddingLiteral

private def manualCombinedInput (parent authorization : Hash32) : ByteArray :=
  parent.toWireBytes ++ authorization.toWireBytes ++ Hash32.zero.toWireBytes

/-- The final commitment message is independently spelled out in raw child
order, including its zero terminator. -/
private def combinedCompositionLiteral : Bool :=
  let parent := hash 0x44
  let authorization := hash 0x55
  let expected := Zcash.Commitments.AuthorizationMerkle.digestHash
    (fakeBlake Zcash.Commitments.HistoryAuthorization.personalization
      (manualCombinedInput parent authorization))
  let swapped := Zcash.Commitments.AuthorizationMerkle.digestHash
    (fakeBlake Zcash.Commitments.HistoryAuthorization.personalization
      (manualCombinedInput authorization parent))
  expected != swapped &&
    Zcash.Commitments.HistoryAuthorization.combine fakeBlake parent authorization == expected

#guard combinedCompositionLiteral

/-- A pre-V5 transaction contributes all ones at its transaction ordinal; this
is distinct from leaf padding and from the V5 authorization commitment. -/
private def preV5PlaceholderLiteral : Bool :=
  match planExact cursor with
  | .error _ => false
  | .ok plan =>
      let projection := plan.project fakeSha fakeBlake
      match projection.authorizationLeaves with
      | preV5 :: v5Authorization :: [] =>
          preV5 == hash 0xff && v5Authorization != hash 0xff
      | _ => false

#guard preV5PlaceholderLiteral

private def parentHistory : Zcash.Commitments.Historical.History :=
  { branchId := branchId .nu5
    leafCount := 1
    nodeCount := 1
    root := hash 0x66
    peaks := #[{ index := 0, entry := ByteArray.empty }] }

private def parentState : State := { controlState with history := some parentHistory }

private def exchange (requests : List Zcash.Primitives.Blake2b256.Batch.Request) :
    List Zcash.Primitives.Blake2b256.Batch.Reply :=
  requests.map fun request => ⟨request, (fakeBlake request.personalization request.input).val⟩

private def emptyReceipt (job : Job) (commitment : Hash32) : Receipt :=
  { job
    ok := true
    code := .ok
    sigops := 0
    merkleRoot := none
    mutated := false
    sproutRoot := none
    sproutFrontier := none
    saplingRoot := none
    saplingFrontier := none
    anchorTrace := []
    history := none
    recoveredOutputs := []
    proofs := 0
    spendSignatures := 0
    bindingSignatures := 0
    blockCommitment := some commitment }

/-- Construct a genuine derived-header scope, then poison only the native
history/authorization receipt.  Both `finish` and `finishM` must reject at the
shared receipt comparison, after their header check has succeeded. -/
private def combinedReceiptLiteral : Bool :=
  match Zcash.Validation.Historical.MixedBlockCommitments.decodeExact fakeSha fakeBlake cursor with
  | .error _ => false
  | .ok result =>
      let combined := Zcash.Commitments.HistoryAuthorization.combine fakeBlake parentHistory.root
        result.authorizationRoot
      let commitments := { result with projection := { result.projection with
        block := { result.projection.block with commitment := combined } } }
      let job : Job :=
        { kind := .historyAuthCommitment
          height := parentState.height + 1
          parentHash := parentState.tip
          blockHash := commitments.projection.block.hash
          rawSha256 := commitments.projection.block.rawSha256
          profileSha256 := parentState.profile.profileSha256
          txIndex := 0
          joinSplitIndex := 0
          previousOutputs := []
          sproutFrontier := ByteArray.empty
          saplingFrontier := ByteArray.empty
          sproutAnchorTrees := []
          history := some parentHistory }
      let prepared : Zcash.Validation.Historical.Prepared :=
        { block := commitments.projection.block
          before := parentState
          era := .nu5
          candidateUtxos := parentState.utxos
          candidateSproutNullifiers := parentState.sprout.nullifiers
          candidateSaplingNullifiers := parentState.sapling.nullifiers
          scriptContexts := []
          feeTotal := 0
          deferredNetChange := 0
          sproutDelta := 0
          saplingDelta := 0
          transparentDelta := 0
          sproutCommitments := 0
          saplingCommitments := 0
          jobs := [job] }
      let selected := { policy parentState.profile.consensus (parentState.height + 1) .nu5 with
        headerRoot := .historyAndAuthorization }
      let scope : MixedBlockValidation.Prepared := ⟨commitments, selected, prepared⟩
      let poisoned := [emptyReceipt job (combined + 1)]
      match checkHeader fakeBlake scope, finish fakeBlake scope poisoned,
          finishM (m := Id) exchange 71 scope poisoned with
      | .ok _, .error .combinedReceipt, .error .combinedReceipt => true
      | _, _, _ => false

#guard combinedReceiptLiteral

end Tests.MixedBlockMutations
