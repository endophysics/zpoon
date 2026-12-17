module

public import Zcash.Validation.Historical.MixedBlockValidationProofs

public section

namespace Downstream.MixedBlockCommitments

open Zcash.Encoding.Fields (Cursor)
open Zcash.Pools.Orchard.NoteTree (Sinsemilla)
open Zcash.Upgrades.Historical
open Zcash.Primitives.Historical
open Zcash.Validation.Historical
open Zcash.Validation.Historical.MixedBlockValidation

/-- A downstream caller supplies primitive interpretations and the existing
unrelated receipt provider, not transaction-identity or authorization-leaf
callbacks. Success of the exact original-byte endpoint retains the complete
mixed source construction and the actual selected header check. -/
theorem exact_bytes_source_and_header
    (sha : Zcash.Primitives.Sha256.Interpretation)
    (blake : Zcash.Primitives.Blake2b256.Interpretation) (sinsemilla : Sinsemilla)
    (pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen) (state : State)
    (cursor : Cursor) (receivedAt : Nat)
    (receipts : Zcash.Validation.Historical.Prepared → List Receipt) (result : Accepted)
    (accepted : validateExact sha blake sinsemilla pedersen state cursor receivedAt receipts = .ok result) :
    Source sha blake state cursor receivedAt result ∧
      result.checked.scope.commitments.transactionTree.root =
        result.checked.scope.commitments.projection.block.merkleRoot ∧
        selectPolicy state.profile (candidate state) = .selected result.checked.scope.selected ∧
          HeaderSource blake result.checked := by
  have source := validateExact_success_source sha blake state cursor receivedAt receipts result accepted
  exact ⟨source, source.1.transactionRoot, source.1.selectedPolicy, source.2.1⟩

/-- The public raw endpoint retains the ordinary header-time admission guard
for the exact source-derived candidate and supplied receipt time. -/
theorem exact_bytes_header_time_bound
    (sha : Zcash.Primitives.Sha256.Interpretation)
    (blake : Zcash.Primitives.Blake2b256.Interpretation) (sinsemilla : Sinsemilla)
    (pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen) (state : State)
    (cursor : Cursor) (receivedAt : Nat)
    (receipts : Zcash.Validation.Historical.Prepared → List Receipt) (result : Accepted)
    (accepted : validateExact sha blake sinsemilla pedersen state cursor receivedAt receipts = .ok result) :
    result.commitments.projection.block.time ≤
      receivedAt + state.profile.consensus.exceptions.localFutureSeconds := by
  have admission := validateExact_success_admission sha blake state cursor receivedAt receipts result accepted
  rcases admission.header with ⟨_, _, _, _, _, _, localFuture, _, _⟩
  exact localFuture

/-- The source-bound fingerprint uses raw SHA byte order, while the independent
header identity retains the ordinary SHA256d `uint256` wire convention. -/
theorem exact_bytes_fingerprint_and_header_identity
    (sha : Zcash.Primitives.Sha256.Interpretation)
    (blake : Zcash.Primitives.Blake2b256.Interpretation) (sinsemilla : Sinsemilla)
    (pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen) (state : State)
    (cursor : Cursor) (receivedAt : Nat)
    (receipts : Zcash.Validation.Historical.Prepared → List Receipt) (result : Accepted)
    (accepted : validateExact sha blake sinsemilla pedersen state cursor receivedAt receipts = .ok result) :
    result.commitments.projection.block.rawSha256.toWireBytes =
      Zcash.Validation.Historical.MixedBlockProjection.reversedDigestBytes (sha
        (Zcash.Validation.Historical.BlockProjection.originalBlockBytes
          result.commitments.projection.view)) ∧
      result.commitments.projection.block.rawSha256.displayHex =
        Zcash.Validation.Historical.MixedBlockProjection.rawDigestHex (sha
          (Zcash.Validation.Historical.BlockProjection.originalBlockBytes
            result.commitments.projection.view)) ∧
        result.commitments.projection.block.hash.toWireBytes =
          (sha (sha (Zcash.Validation.Historical.BlockProjection.originalHeaderBytes
            result.commitments.projection.view.header)).val).val := by
  have source := validateExact_success_source sha blake state cursor receivedAt receipts result accepted
  have projectionSource := source.1.commitments.projection
  obtain ⟨fingerprintWire, fingerprintDisplay⟩ := projectionSource.fingerprint_representation
  refine ⟨fingerprintWire, fingerprintDisplay, ?_⟩
  exact projectionSource.headerIdentity_wire

/-- The accepted block contains the original V6 occurrence's complete DTO and
both leaves at the same ordinal. Both tree relations refer to those same
lists, and the checked header depends on the selected retained parent. -/
theorem exact_v6_occurrence_and_trees
    (sha : Zcash.Primitives.Sha256.Interpretation)
    (blake : Zcash.Primitives.Blake2b256.Interpretation) (sinsemilla : Sinsemilla)
    (pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen) (state : State)
    (cursor : Cursor) (receivedAt : Nat)
    (receipts : Zcash.Validation.Historical.Prepared → List Receipt) (result : Accepted)
    (accepted : validateExact sha blake sinsemilla pedersen state cursor receivedAt receipts = .ok result)
    (ordinal : Nat) (view : Zcash.Transaction.V6.View)
    (selected : result.commitments.projection.view.transactions[ordinal]? = some (.v6 view)) :
    ∃ tx authorization,
      result.commitments.projection.block.transactions[ordinal]? = some tx ∧
      result.commitments.projection.transactionLeaves[ordinal]? = some tx.hash ∧
      result.commitments.projection.authorizationLeaves[ordinal]? = some authorization ∧
      tx.authDigest = some authorization ∧
      V6ComputedProjection.Record blake view.bytes view tx ∧
      MixedBlockCommitments.Source sha blake cursor result.commitments ∧ HeaderSource blake result.checked := by
  have source := validateExact_success_source sha blake state cursor receivedAt receipts result accepted
  obtain ⟨_, tx, _, authorization, dto, identityLeaf, authLeaf, record, _, authSource, _, _⟩ :=
    source.1.commitments.projection.v6_leaves_at selected
  obtain ⟨other, otherSource, present⟩ := record.authorization
  have agree := authSource.canonical.trans otherSource.canonical.symm
  exact ⟨tx, _, dto, identityLeaf, authLeaf, by simpa only [← agree] using present, record,
    source.1.commitments, source.2.1⟩


/-- Under the staged decoder's existing truthful-reply and preflight premises,
the actual installed result retains the same header-time admission guard. -/
theorem staged_exact_result_header_time_bound
    (sha : Zcash.Primitives.Sha256.Interpretation)
    (blake : Zcash.Primitives.Blake2b256.Interpretation)
    (shaExchange : List Zcash.Primitives.Sha256.Batch.Request →
      List Zcash.Primitives.Sha256.Batch.Reply)
    (blakeExchange : List Zcash.Primitives.Blake2b256.Batch.Request →
      List Zcash.Primitives.Blake2b256.Batch.Reply)
    (shaTruth : ∀ requests,
      Zcash.Primitives.Sha256.Batch.Truthful sha requests (shaExchange requests))
    (blakeTruth : ∀ requests,
      Zcash.Primitives.Blake2b256.Batch.Truthful blake requests (blakeExchange requests))
    (historyExchange : Zcash.Commitments.History.HashCall →
      Zcash.Primitives.Blake2b256.Batch.Request →
      Except HistoryStaged.Error (List Zcash.Primitives.Blake2b256.Batch.Reply))
    (historyTruth : ∀ call request replies, historyExchange call request = .ok replies →
      Zcash.Primitives.Blake2b256.Batch.Truthful blake [request] replies)
    {sinsemilla : Sinsemilla} {pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen}
    (noteExchange : NoteTreeStaged.Request → Except NoteTreeStaged.Error (List NoteTreeStaged.Reply))
    (noteTruth : NoteTreeStaged.Truthful sinsemilla noteExchange)
    (saplingExchange : SaplingTreeStaged.Request → Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply))
    (saplingTruth : SaplingTreeStaged.Truthful pedersen saplingExchange)
    (job noteJob : Nat) (state : State) {cursor : Cursor} {plan : MixedBlockProjection.Plan}
    (planned : MixedBlockProjection.planExact cursor = .ok plan)
    (count : MixedBlockCommitments.checkCount plan.view.transactions.length = .ok ())
    (bound : MixedBlockCommitments.Staged.ResourceBound plan) (receivedAt : Nat)
    (scope : MixedBlockValidation.Prepared) (receipts : List Receipt) (result : Accepted)
    (prepared : prepareExactM (m := Id) shaExchange blakeExchange job state cursor receivedAt = .ok scope)
    (accepted : finishM (m := Id) blakeExchange historyExchange noteExchange saplingExchange job noteJob scope receipts = .ok result) :
    result.commitments.projection.block.time ≤
      receivedAt + state.profile.consensus.exceptions.localFutureSeconds := by
  have admission := staged_success_admission sha blake shaExchange blakeExchange shaTruth blakeTruth
    historyExchange historyTruth noteExchange noteTruth saplingExchange saplingTruth job noteJob state planned count bound receivedAt
    scope receipts result prepared accepted
  rcases admission.header with ⟨_, _, _, _, _, _, localFuture, _, _⟩
  exact localFuture
end Downstream.MixedBlockCommitments
