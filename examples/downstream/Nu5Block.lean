import Zcash.Validation.Historical.V5ProjectionProofs

namespace Downstream.Nu5Block

open Zcash.Encoding.Fields (Cursor Span BytesSpec)
open Zcash.Validation.Historical.V5Projection

/-- The public supported-block endpoint frames the original block bytes. From a
selected V5 occurrence, the downstream caller obtains a same-index Sapling
spend authorization slice and assembles the historical DTO only with visibly
external identity and authorization-digest roles. No faithful native DTO,
proof verification, or canonical proof-length claim is assumed. -/
theorem sapling_authorization_from_original_block
    (roles : Roles) (raw : ByteArray) (block : Zcash.Block.Supported.View) (index : Nat)
    (v5 : Zcash.Transaction.V5.View) (spendIndex : Nat)
    (spend : Zcash.Pools.Sapling.WireV5.Spend.View)
    (decoded : Zcash.Block.Supported.decodeExact ⟨raw, 0, raw.size⟩ = .ok block)
    (selected : block.transactions[index]? = some (.v5 v5))
    (spendAt : v5.sapling.spends[spendIndex]? = some spend)
    (admission : DTOAdmission (fields v5)) :
    ∃ (scope : Scope) (transaction : Zcash.Validation.Historical.Transaction)
      (bound : Scope.FromBody scope (fields v5)),
      bodyAt block index = some (scope, fields v5) ∧
        transaction = assemble roles scope (fields v5) admission bound ∧
          transaction.hash = roles.transactionId index (raw.extract v5.span.start v5.span.stop) ∧
            transaction.authDigest =
              some (roles.authorizationDigest index (raw.extract v5.span.start v5.span.stop)) ∧
              scope.extract = raw.extract v5.span.start v5.span.stop ∧
                ∃ proof signature spendStart spendNext proofStart proofNext signatureStart signatureNext,
                  v5.sapling.spendProofs[spendIndex]? = some proof ∧
                    v5.sapling.spendAuthSigs[spendIndex]? = some signature ∧
                      Zcash.Pools.Sapling.WireV5.Spend.ViewWireSpec spendStart spend spendNext ∧
                        BytesSpec Zcash.Pools.Sapling.WireV5.proofBytes
                          proofStart proof proofNext ∧
                          BytesSpec Zcash.Pools.Sapling.WireV5.spendAuthSigBytes
                            signatureStart signature signatureNext ∧
                            spendStart.bytes = raw ∧ proofStart.bytes = raw ∧
                              signatureStart.bytes = raw := by
  have blockSource := (Zcash.Block.Supported.decodeExact_view_iff ⟨raw, 0, raw.size⟩ block).mp decoded
  have occurrence := blockSource.transaction_at selected
  obtain ⟨source, sourceBytes, _, _⟩ := occurrence
  change v5.cursor.bytes = raw at sourceBytes
  have v5Source : Zcash.Transaction.V5.ViewWireSpec v5.cursor v5 v5.next := by
    change Zcash.Transaction.V5.ViewWireSpec v5.cursor v5 v5.next at source
    exact source
  let scope := Scope.ofView index v5
  let body := fields v5
  have selectedBody : bodyAt block index = some (scope, body) := by
    simpa [scope, body] using bodyAt_v5 block index v5 selected
  have scopeBody : Scope.FromBody scope body := by
    exact ⟨rfl, rfl, rfl⟩
  let transaction := assemble roles scope body admission scopeBody
  have scopeBytes : scope.extract = raw.extract v5.span.start v5.span.stop := by
    change v5.cursor.bytes.extract v5.span.start v5.span.stop = raw.extract v5.span.start v5.span.stop
    rw [sourceBytes]
  obtain ⟨proof, signature, spendStart, spendNext, proofStart, proofNext,
    signatureStart, signatureNext, proofAt, signatureAt, spendWire, proofWire, signatureWire,
    spendBytes, proofBytes, signatureBytes, _, _, _⟩ :=
      fields_sapling_spend_proof_signature v5Source spendAt
  have spendRaw : spendStart.bytes = raw := spendBytes.trans sourceBytes
  have proofRaw : proofStart.bytes = raw := proofBytes.trans sourceBytes
  have signatureRaw : signatureStart.bytes = raw := signatureBytes.trans sourceBytes
  refine ⟨scope, transaction, scopeBody, selectedBody, rfl, ?_, ?_, scopeBytes,
    proof, signature, spendStart, spendNext, proofStart, proofNext, signatureStart, signatureNext,
    proofAt, signatureAt, spendWire, proofWire, signatureWire, spendRaw, proofRaw, signatureRaw⟩
  · change roles.transactionId index scope.extract = _
    rw [scopeBytes]
  · change some (roles.authorizationDigest index scope.extract) = _
    rw [scopeBytes]

end Downstream.Nu5Block
