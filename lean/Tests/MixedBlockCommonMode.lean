module

import Zcash.Validation.Historical.MixedBlockValidationProofs
meta import Zcash.Validation.Historical.MixedBlockValidationProofs

namespace Tests.MixedBlockCommonMode

open Zcash.Encoding.Fields
open Zcash.Types
open Zcash.Validation.Historical
open Zcash.Validation.Historical.MixedBlockProjection
open Zcash.Validation.Historical.MixedBlockCommitments

private def fill (size : Nat) (byte : UInt8) : ByteArray :=
  ⟨Array.replicate size byte⟩

private def score (bytes : ByteArray) : Nat :=
  bytes.data.foldl (fun total byte => (total * 17 + byte.toNat) % 251) 0

/-- A nonconstant test interpretation that lets the two actual construction
routes be compared without asserting a cryptographic implementation. -/
private def fakeBlake : Zcash.Primitives.Blake2b256.Interpretation := fun person message =>
  ⟨⟨Array.replicate 32 (UInt8.ofNat ((score person.1 + score message) % 256))⟩,
    by simp only [ByteArray.size, Array.size_replicate]⟩

private def fakeSha : Zcash.Primitives.Sha256.Interpretation := fun message =>
  ⟨⟨Array.replicate 32 (UInt8.ofNat (score message % 256))⟩,
    by simp only [ByteArray.size, Array.size_replicate]⟩

private def header : ByteArray := fill 140 0 ++ ByteArray.mk #[0]
private def v1 : ByteArray := ByteArray.mk #[1, 0, 0, 0, 0, 0, 1, 0, 0, 0]
private def v5 : ByteArray :=
  ByteArray.mk #[5, 0, 0, 0x80, 0x0a, 0x27, 0xa7, 0x26, 0xb4, 0xd0, 0xd6, 0xc2,
    0x21, 0x43, 0x65, 0x87, 0x78, 0x56, 0x34, 0x12, 0, 0, 0, 0, 0]

private def v6Header : ByteArray :=
  ByteArray.mk #[6, 0, 0, 128, 152, 182, 132, 216, 91, 22, 165, 55,
    16, 0, 0, 0, 17, 0, 0, 0]

private def v6Pool (flags balance action anchor proof signature binding : UInt8) : ByteArray :=
  ByteArray.mk #[1] ++ fill 820 action ++ ByteArray.mk #[flags] ++
    ByteArray.mk #[balance, 0, 0, 0, 0, 0, 0, 0] ++ fill 32 anchor ++
      ByteArray.mk #[2, proof, proof] ++ fill 64 signature ++ fill 64 binding

private def v6WithPools (orchardFlags orchardAction ironwoodAction authorizationByte : UInt8) : ByteArray :=
  v6Header ++ ByteArray.mk #[0, 0, 0, 0] ++
    v6Pool orchardFlags 9 orchardAction 0x42 authorizationByte authorizationByte authorizationByte ++
      v6Pool 6 10 ironwoodAction 0x52 authorizationByte authorizationByte authorizationByte

private def firstV6 : ByteArray := v6WithPools 3 0x41 0x61 0x44
private def secondV6 : ByteArray := v6WithPools 3 0x71 0x91 0x64
private def source : ByteArray := header ++ ByteArray.mk #[4] ++ v1 ++ v5 ++ firstV6 ++ secondV6
private def cursor : Cursor := ⟨source, 0, source.size⟩

private def routesAgree : Bool := Id.run do
  let shaExchange (requests : List Zcash.Primitives.Sha256.Batch.Request) :
      StateM (List Zcash.Primitives.Blake2b256.Batch.Request)
        (List Zcash.Primitives.Sha256.Batch.Reply) :=
    pure (requests.map fun request => ⟨request, (fakeSha request.input).val⟩)
  let blakeExchange (requests : List Zcash.Primitives.Blake2b256.Batch.Request) :
      StateM (List Zcash.Primitives.Blake2b256.Batch.Request)
        (List Zcash.Primitives.Blake2b256.Batch.Reply) := do
    modify fun seen => seen ++ requests
    pure (requests.map fun request =>
      ⟨request, (fakeBlake request.personalization request.input).val⟩)
  let (staged, seen) :=
    (Zcash.Validation.Historical.MixedBlockCommitments.Staged.decodeExactM
      (m := StateM (List Zcash.Primitives.Blake2b256.Batch.Request))
      shaExchange blakeExchange 47 cursor).run []
  match planExact cursor, staged,
      Zcash.Validation.Historical.MixedBlockCommitments.decodeExact fakeSha fakeBlake cursor with
  | .ok plan, .ok stagedResult, .ok pureResult =>
      match plan.transactions, stagedResult.projection.block.transactions,
          pureResult.projection.block.transactions with
      | [.preV5 _ _ _, .v5 _ _, .v6 first _, .v6 second _],
          [_, _, stagedFirst, stagedSecond], [_, _, pureFirst, pureSecond] =>
          stagedFirst == pureFirst && stagedSecond == pureSecond &&
            stagedResult.projection.authorizationLeaves == pureResult.projection.authorizationLeaves &&
              stagedResult.transactionTree.root == pureResult.transactionTree.root &&
                stagedResult.transactionTree.mutated == pureResult.transactionTree.mutated &&
                  stagedResult.authorizationRoot == pureResult.authorizationRoot &&
                    pureFirst.hash == Zcash.Validation.Historical.V6ComputedProjection.hash32
                      (Zcash.Transaction.Identity.V6.digest fakeBlake first).raw &&
                      pureSecond.hash == Zcash.Validation.Historical.V6ComputedProjection.hash32
                        (Zcash.Transaction.Identity.V6.digest fakeBlake second).raw &&
                        pureFirst.authDigest == some (Zcash.Validation.Historical.V6ComputedProjection.hash32
                          (Zcash.Transaction.AuthorizationCommitment.V6.digest fakeBlake first).raw) &&
                          pureSecond.authDigest == some (Zcash.Validation.Historical.V6ComputedProjection.hash32
                            (Zcash.Transaction.AuthorizationCommitment.V6.digest fakeBlake second).raw) &&
                            seen.any (fun request => request.occurrence == 2 && request.version == some 6) &&
                              seen.any (fun request => request.occurrence == 3 && request.version == some 6)
      | _, _, _ => false
  | _, _, _ => false

/-- Frozen original meaning: V6 authorization leaves are their retained DTO
commitments, not their TxIDs. The common-mode mutant must reject this guard. -/
private def originalV6AuthorizationLeaves : Bool :=
  match planExact cursor,
      Zcash.Validation.Historical.MixedBlockCommitments.decodeExact fakeSha fakeBlake cursor with
  | .ok plan, .ok result =>
      match plan.transactions, result.projection.block.transactions, result.projection.authorizationLeaves with
      | [.preV5 _ _ _, .v5 _ _, .v6 _ _, .v6 _ _],
          [_, _, first, second], [_, _, firstLeaf, secondLeaf] =>
          firstLeaf == first.authDigest.getD Hash32.zero &&
            secondLeaf == second.authDigest.getD Hash32.zero &&
              firstLeaf != first.hash && secondLeaf != second.hash
      | _, _, _ => false
  | _, _ => false

/-- This marker is emitted by the mutation run: the two real constructors agree
while the V6 block-leaf selector has been changed. -/
private def selectorUsesV6Txids : Bool :=
  match Zcash.Validation.Historical.MixedBlockCommitments.decodeExact fakeSha fakeBlake cursor with
  | .ok result =>
      match result.projection.block.transactions, result.projection.authorizationLeaves with
      | [_, _, first, second], [_, _, firstLeaf, secondLeaf] =>
          firstLeaf == first.hash && secondLeaf == second.hash &&
            first.authDigest != some first.hash && second.authDigest != some second.hash
      | _, _ => false
  | .error _ => false

#eval if routesAgree && selectorUsesV6Txids then
  "mixed-common-mode: two-routes-agree-on-v6-txid-leaves"
else "mixed-common-mode: selector-is-original"

#guard routesAgree
#guard originalV6AuthorizationLeaves

end Tests.MixedBlockCommonMode
