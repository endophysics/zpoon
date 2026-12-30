module

import Zcash.Primitives.Sha256.Batch.Exec
import Zcash.Block.Supported.Identity.Batches
import Zcash.Transaction.Identity.PreV5.Exec
import Zcash.Validation.Historical.SupportedIdentityExec
meta import Zcash.Primitives.Sha256.Batch.Exec
meta import Zcash.Block.Supported.Identity.Batches
meta import Zcash.Transaction.Identity.PreV5.Exec
meta import Zcash.Validation.Historical.SupportedIdentityExec

namespace Tests.WirePreV5IdentityDomain

open Zcash.Encoding.Fields (Cursor)
open Zcash.Primitives.Sha256
open Zcash.Transaction.Identity.PreV5

private def exact (bytes : ByteArray) : Cursor := ⟨bytes, 0, bytes.size⟩

private def v1 : ByteArray := ⟨#[1, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

-- An unflagged raw version 5 remains an effective-V2 representation.
private def effectiveV2Alias : ByteArray := ⟨#[5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def v3 : ByteArray :=
  ⟨#[3, 0, 0, 0x80, 0x70, 0x82, 0xc4, 0x03, 0, 0, 0x34, 0x12,
    0, 0, 0x78, 0x56, 0, 0, 0]⟩

private def v4 : ByteArray :=
  ⟨#[4, 0, 0, 0x80, 0x85, 0x20, 0x2f, 0x89, 0, 0, 0x34, 0x12,
    0, 0, 0x78, 0x56, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

-- The 25-byte empty ZIP 225 representation has the selected envelope, three
-- zero common words, and five zero component counts.
private def v5 : ByteArray :=
  ⟨#[5, 0, 0, 0x80, 0x0a, 0x27, 0xa7, 0x26] ++ Array.replicate 17 0⟩

-- The 26-byte empty ZIP 229 representation retains all five common words and
-- the six mandatory zero count prefixes, including Ironwood.
private def v6 : ByteArray :=
  ⟨#[6, 0, 0, 0x80, 0x98, 0xb6, 0x84, 0xd8] ++ Array.replicate 18 0⟩

/-- One V4 occurrence followed by V5 proves the full block is framed before
the pre-V5 identity boundary refuses it. -/
private def mixedBlock : ByteArray :=
  ByteArray.mk (Array.replicate 140 0 ++ #[0, 2]) ++ v4 ++ v5

private def mixedV6Block : ByteArray :=
  ByteArray.mk (Array.replicate 140 0 ++ #[0, 2]) ++ v4 ++ v6

private def testSha (_ : ByteArray) : Digest :=
  ⟨ByteArray.mk (Array.replicate 32 0), by decide⟩

private def callbacks : Zcash.Validation.Historical.SupportedIdentity.Callbacks where
  rawSha256 := fun _ => Zcash.Types.Hash32.zero
  headerId := fun _ => Zcash.Types.Hash32.zero

private def accepted (bytes : ByteArray) : Bool :=
  match decodeExact testSha (exact bytes) with
  | .ok _ => true
  | .error _ => false

private def framedMixed : Bool :=
  match Zcash.Block.Supported.decodeExact (exact mixedBlock) with
  | .ok view =>
      match view.transactions with
      | [.v4 _, .v5 _] => true
      | _ => false
  | .error _ => false

private def framedV6 : Bool :=
  match Zcash.Block.Supported.decodeExact (exact mixedV6Block) with
  | .ok view =>
      match view.transactions with
      | [.v4 _, .v6 _] => true
      | _ => false
  | .error _ => false

private def refusedV5 : Bool :=
  match decodeExact testSha (exact v5) with
  | .error .unsupportedIdentity => true
  | _ => false

private def refusedV6 : Bool :=
  match decodeExact testSha (exact v6) with
  | .error .unsupportedIdentity => true
  | _ => false

private def directMixedRefused : Bool :=
  match Zcash.Block.Supported.Identity.decodeExact testSha (exact mixedBlock) with
  | .error .unsupportedIdentity => true
  | _ => false

private def traceExchange
    (_ : List Zcash.Primitives.Sha256.Batch.Request) :
    StateM Nat (List Zcash.Primitives.Sha256.Batch.Reply) :=
  fun calls => ([], calls + 1)

private def stagedV5WithoutRequests : Bool :=
  let (result, calls) :=
    (Zcash.Block.Supported.Identity.decodeBatchesM (m := StateM Nat) traceExchange 0
      (exact mixedBlock)).run 0
  match result with
  | .error .unsupportedIdentity => calls == 0
  | _ => false

private def historicalMixedRefused : Bool :=
  match Zcash.Validation.Historical.SupportedIdentity.decodeExact testSha callbacks (exact mixedBlock) with
  | .error .unsupportedIdentity => true
  | _ => false

private def fallback : Zcash.Primitives.Historical.HistoricalPrimitives where
  parseBlock := fun _ => none
  sha256 := fun _ => Zcash.Types.Hash32.zero
  headerHash := fun _ => Zcash.Types.Hash32.zero
  equihash := fun _ => False
  merkle := fun raw => (Zcash.Types.Hash32.zero, raw == mixedBlock)
  legacySigops := fun _ => 0
  scripts := fun _ _ _ => none
  joinSplitAuthorization := fun _ => False
  phgrProof := fun _ => False
  groth16Proof := fun _ => False
  saplingProofsAndAuthorization := fun _ _ _ => False
  sproutAnchorTrace := fun _ _ _ => none
  sproutAppend := fun _ _ => none
  saplingAppend := fun _ _ => none
  historyAppend := fun _ _ _ _ _ => none
  coinbaseRecovery := fun _ _ => none
  orchardProofAndAuthorization := fun _ _ _ _ _ _ => False
  orchardSignatures := fun _ _ _ _ _ => False
  ironwoodSignatures := fun _ _ _ _ _ => False
  orchardAppend := fun _ _ => none
  historyAuthCommitment := fun _ _ => none
  orchardCoinbaseRecovery := fun _ _ => none
  ironwoodProofAndAuthorization := fun _ _ _ _ _ _ => False
  ironwoodAppend := fun _ _ => none
  ironwoodCoinbaseRecovery := fun _ _ => none

private def fallbackReceivesOriginal : Bool :=
  (Zcash.Validation.Historical.SupportedIdentity.withSupportedMerkle testSha fallback).merkle mixedBlock ==
    fallback.merkle mixedBlock

-- Existing pre-V5 aliases retain their SHA-256d identity capability. A mixed
-- V4/V5 block is fully framed but remains outside it; direct and historical
-- identity assembly refuse it and fallback receives the exact original block bytes.
#guard accepted v1 && accepted effectiveV2Alias && accepted v3 && accepted v4 &&
  framedMixed && framedV6 && refusedV5 && refusedV6 && directMixedRefused && historicalMixedRefused &&
    fallbackReceivesOriginal

-- The staged identity path refuses the complete mixed block before issuing a
-- transaction SHA request, even though a V4 occurrence precedes V5.
#guard stagedV5WithoutRequests

end Tests.WirePreV5IdentityDomain
