import Zcash.Validation.Historical.SupportedBlockProjectionProofs

namespace Downstream.SaplingBlock

open Zcash.Encoding.Fields (Cursor)
open Zcash.Validation.Historical.SupportedBlockProjection

/-- Exact whole-payload decoding gives an indexed V4 occurrence and every
consensus-relevant projected field. Opaque proof, ciphertext, and signature
bytes remain accessible only through explicit materialization from the original
raw payload. This source relation neither supplies native acceptance nor proves
height-specific admission; transaction-ID computation is the separate callback
`digests.transactionId`. -/
theorem v4_occurrence_from_payload (digests : Digests) (raw : ByteArray)
    (block : Zcash.Primitives.Historical.Block) (view : Zcash.Block.Supported.View)
    (index : Nat) (sourceView : Zcash.Transaction.V4.View)
    (decoded : decodeExact digests ⟨raw, 0, raw.size⟩ = .ok (block, view))
    (indexed : view.transactions[index]? = some (.v4 sourceView)) :
    ∃ transaction, block.transactions[index]? = some transaction ∧
      Zcash.Validation.Historical.SupportedProjection.AtBlockIndex Zcash.Block.Supported.Occurs
        digests.transactionId raw index sourceView.span transaction ∧
      transaction.hash = digests.transactionId (sourceView.span.extract raw) ∧
      transaction.rawSize = (sourceView.span.extract raw).size ∧
      transaction.version = Int.ofNat sourceView.version.raw ∧
      transaction.overwintered = sourceView.version.overwintered ∧
      transaction.versionGroupId = sourceView.groupId.toNat ∧
      transaction.expiryHeight = sourceView.expiryHeight.toNat ∧
      transaction.lockTime = sourceView.lockTime.toNat ∧
      transaction.inputs = (sourceView.inputs.map fun input =>
        { point := input.previousOutput
          sequence := input.sequence.toNat
          scriptSig := input.scriptSig.extract raw }) ∧
      transaction.outputs = (sourceView.outputs.map fun output =>
        { value := output.value
          scriptPubKey := output.scriptPubKey.extract raw }) ∧
      transaction.joinSplits = sourceView.joinSplits.map Zcash.Pools.Sprout.Groth16Wire.nativeFields ∧
      transaction.saplingBalance = sourceView.saplingBalance ∧
      transaction.saplingSpends = sourceView.spends.map (fun spend => ⟨spend.anchor, spend.nullifier⟩) ∧
      transaction.saplingCommitments = sourceView.saplingOutputs.map (fun output => output.cmu) ∧
      transaction.consensusBranchId = none ∧ transaction.authDigest = none ∧
      transaction.orchard = none ∧ transaction.ironwood = none ∧
      sourceView.cursor.bytes = raw ∧
      sourceView.materialize.spends =
        sourceView.spends.map (Zcash.Pools.Sapling.WireV4.Spend.View.materialize raw) ∧
      sourceView.materialize.saplingOutputs =
        sourceView.saplingOutputs.map (Zcash.Pools.Sapling.WireV4.Output.View.materialize raw) ∧
      sourceView.materialize.joinSplits =
        sourceView.joinSplits.map (Zcash.Pools.Sprout.Groth16Wire.View.materialize raw) ∧
      sourceView.materialize.authorization = sourceView.authorization.map
        (Zcash.Transaction.JoinSplitAuthorization.AuthorizationView.materialize raw) ∧
      sourceView.materialize.bindingSig = sourceView.bindingSig.map (·.extract raw) := by
  have source := (decodeExact_iff digests ⟨raw, 0, raw.size⟩ block view).mp decoded
  obtain ⟨wire, fields, _⟩ := source
  obtain ⟨transaction, lookup, derived⟩ := fields.at indexed
  have cursorEq := restrictedCursor_eq_of_block wire indexed
  have projection := derived.toSupportedProjection
  have binding := transaction_binding derived
  obtain ⟨version, overwintered, group, expiry, lockTime, inputs, outputs, joinSplits, balance,
    spends, commitments, branch, authDigest, orchard, ironwood⟩ := derived.v4_fields_binding
  have sourceBytes : sourceView.cursor.bytes = raw := by
    obtain ⟨_, bytes, _, _⟩ := wire.transaction_at indexed
    change sourceView.cursor.bytes = raw at bytes
    exact bytes

  have rawInputs : transaction.inputs = sourceView.inputs.map fun input =>
      { point := input.previousOutput
        sequence := input.sequence.toNat
        scriptSig := input.scriptSig.extract raw } := by
    simpa [sourceBytes] using inputs
  have rawOutputs : transaction.outputs = sourceView.outputs.map fun output =>
      { value := output.value
        scriptPubKey := output.scriptPubKey.extract raw } := by
    simpa [sourceBytes] using outputs
  have rawMaterial :
      sourceView.materialize.spends =
        sourceView.spends.map (Zcash.Pools.Sapling.WireV4.Spend.View.materialize raw) ∧
      sourceView.materialize.saplingOutputs =
        sourceView.saplingOutputs.map (Zcash.Pools.Sapling.WireV4.Output.View.materialize raw) ∧
      sourceView.materialize.joinSplits =
        sourceView.joinSplits.map (Zcash.Pools.Sprout.Groth16Wire.View.materialize raw) ∧
      sourceView.materialize.authorization = sourceView.authorization.map
        (Zcash.Transaction.JoinSplitAuthorization.AuthorizationView.materialize raw) ∧
      sourceView.materialize.bindingSig = sourceView.bindingSig.map (·.extract raw) := by
    simp [Zcash.Transaction.V4.View.materialize, Zcash.Transaction.V4.View.bytes, sourceBytes]
  refine ⟨transaction, lookup, ?_, ?_, ?_, version, overwintered, group, expiry, lockTime,
    rawInputs, rawOutputs, joinSplits, balance, spends, commitments, branch, authDigest, orchard, ironwood,
    sourceBytes, rawMaterial⟩
  · refine ⟨⟨view, .v4 sourceView, wire, indexed, rfl⟩, ?_⟩
    simpa [cursorEq, Zcash.Transaction.Supported.View.span] using
      (show Zcash.Validation.Historical.SupportedProjection.SourceFields digests.transactionId
        (restrictedCursor (.v4 sourceView)) transaction from
          ⟨restrictedView (.v4 sourceView), projection⟩)
  · simpa [cursorEq, Zcash.Transaction.Supported.View.span,
      Zcash.Validation.Historical.LegacyProjection.originalBytes,
      Zcash.Encoding.Fields.Span.extract] using binding.2.1
  · simpa [cursorEq, Zcash.Transaction.Supported.View.span,
      Zcash.Validation.Historical.LegacyProjection.originalBytes,
      Zcash.Encoding.Fields.Span.extract] using binding.2.2

end Downstream.SaplingBlock
