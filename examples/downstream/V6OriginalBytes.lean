module

public import Zcash.Transaction.V6.ValueReadbackProofs
public import Zcash.Validation.Historical.V6ProjectionProofs

public section

namespace Downstream.V6OriginalBytes

open Zcash.Encoding.Fields (Cursor Span BytesSpec)
open Zcash.Validation.Historical.V6Projection

/-- From exact original block bytes, an indexed V6 occurrence reconstructs its
own original interval, derives both separately named pool signatures at their
actual Action ordinals, and conditionally assembles the historical record only
with external identity and authorization roles. -/
theorem original_reconstruction_and_pool_material
    (roles : Roles) (raw : ByteArray) (block : Zcash.Block.Supported.View) (index : Nat)
    (v6 : Zcash.Transaction.V6.View) (orchardIndex ironwoodIndex : Nat)
    (orchardAction ironwoodAction : Zcash.Pools.Orchard.WireV5.Action.View)
    (decoded : Zcash.Block.Supported.decodeExact ⟨raw, 0, raw.size⟩ = .ok block)
    (selected : block.transactions[index]? = some (.v6 v6))
    (orchardAt : v6.orchard.actions[orchardIndex]? = some orchardAction)
    (ironwoodAt : v6.ironwood.actions[ironwoodIndex]? = some ironwoodAction)
    (admission : DTOAdmission (fields (restrictOccurrence v6))) :
    ∃ (scope : Scope) (body : Body) (transaction : Zcash.Validation.Historical.Transaction)
      (bodyAdmission : DTOAdmission body) (bound : Scope.FromBody scope body),
      bodyAt block index = some (scope, body) ∧
        transaction = assemble roles scope body bodyAdmission bound ∧
          Zcash.Transaction.V6.encode v6.materialize = some (raw.extract v6.span.start v6.span.stop) ∧
            transaction.hash = roles.transactionId index (raw.extract v6.span.start v6.span.stop) ∧
              transaction.authDigest =
                some (roles.authorizationDigest index (raw.extract v6.span.start v6.span.stop)) ∧
                ∃ orchardMiddle orchardTail orchardSignature orchardFirst orchardLast orchardAfterActions
                  orchardSignatureFirst orchardSignatureLast,
                  v6.orchard.tail = some orchardTail ∧
                    orchardTail.actionSigs[orchardIndex]? = some orchardSignature ∧
                    Zcash.Pools.Orchard.WireV5.Action.ViewWireSpec
                      orchardFirst orchardAction orchardLast ∧
                    Zcash.Pools.Orchard.WireV5.Tail.ViewWireSpec
                      v6.orchard.actions.length orchardAfterActions orchardTail orchardMiddle ∧
                    BytesSpec Zcash.Pools.Orchard.WireV5.Tail.actionSigBytes
                      orchardSignatureFirst orchardSignature orchardSignatureLast ∧
                    orchardFirst.bytes = raw ∧ orchardSignatureFirst.bytes = raw ∧
                    ∃ ironwoodTail ironwoodSignature ironwoodFirst ironwoodLast ironwoodAfterActions
                      ironwoodSignatureFirst ironwoodSignatureLast,
                      v6.ironwood.tail = some ironwoodTail ∧
                        ironwoodTail.actionSigs[ironwoodIndex]? = some ironwoodSignature ∧
                        Zcash.Pools.Orchard.WireV5.Action.ViewWireSpec
                          ironwoodFirst ironwoodAction ironwoodLast ∧
                        Zcash.Pools.Orchard.WireV5.Tail.ViewWireSpec
                          v6.ironwood.actions.length ironwoodAfterActions ironwoodTail v6.next ∧
                        BytesSpec Zcash.Pools.Orchard.WireV5.Tail.actionSigBytes
                          ironwoodSignatureFirst ironwoodSignature ironwoodSignatureLast ∧
                        ironwoodFirst.bytes = raw ∧ ironwoodSignatureFirst.bytes = raw := by
  have blockSource :=
    (Zcash.Block.Supported.decodeExact_view_iff ⟨raw, 0, raw.size⟩ block).mp decoded
  obtain ⟨source, sourceBytes, _, _⟩ := blockSource.transaction_at selected
  have v6Source : Zcash.Transaction.V6.ViewWireSpec v6.cursor v6 v6.next := by
    change Zcash.Transaction.V6.ViewWireSpec v6.cursor v6 v6.next at source
    exact source
  have v6Bytes : v6.cursor.bytes = raw := by
    change v6.cursor.bytes = raw at sourceBytes
    exact sourceBytes
  have v6Raw : v6.bytes = raw := by
    change v6.common.cursor.bytes = raw
    exact v6Bytes
  let restricted := restrictOccurrence v6
  let scope := Scope.ofView index restricted
  let body := fields restricted
  have selectedBody : bodyAt block index = some (scope, body) := by
    simpa [scope, body] using bodyAt_v6 block index v6 selected
  have scopeBody : Scope.FromBody scope body := ⟨rfl, rfl, rfl⟩
  let transaction := assemble roles scope body admission scopeBody
  have scopeBytes : scope.extract = raw.extract v6.span.start v6.span.stop := by
    change v6.cursor.bytes.extract v6.span.start v6.span.stop = raw.extract v6.span.start v6.span.stop
    rw [v6Bytes]
  have reconstructed : Zcash.Transaction.V6.encode v6.materialize =
      some (raw.extract v6.span.start v6.span.stop) := by
    calc
      Zcash.Transaction.V6.encode v6.materialize = some (v6.span.extract v6.bytes) :=
        v6Source.encode_original
      _ = some (raw.extract v6.span.start v6.span.stop) := by
        change some (v6.bytes.extract v6.span.start v6.span.stop) =
          some (raw.extract v6.span.start v6.span.stop)
        rw [v6Raw]
  obtain ⟨orchardMiddle, orchardTail, orchardSignature, orchardFirst, orchardLast, orchardAfterActions,
    orchardSignatureFirst, orchardSignatureLast, orchardTailPresent, orchardSignatureAt, orchardWire,
    orchardTailWire, orchardSignatureWire, orchardBytes, orchardSignatureBytes, _, _, _, _⟩ :=
      fields_orchard_action_signature_association v6Source orchardAt
  obtain ⟨ironwoodTail, ironwoodSignature, ironwoodFirst, ironwoodLast, ironwoodAfterActions,
    ironwoodSignatureFirst, ironwoodSignatureLast, ironwoodTailPresent, ironwoodSignatureAt,
    ironwoodWire, ironwoodTailWire, ironwoodSignatureWire, ironwoodBytes, ironwoodSignatureBytes,
    _, _, _, _, _⟩ := fields_ironwood_action_signature_association v6Source ironwoodAt
  refine ⟨scope, body, transaction, admission, scopeBody, selectedBody, rfl, reconstructed, ?_, ?_,
    orchardMiddle, orchardTail, orchardSignature, orchardFirst, orchardLast, orchardAfterActions,
    orchardSignatureFirst, orchardSignatureLast, orchardTailPresent, orchardSignatureAt, orchardWire,
    orchardTailWire, orchardSignatureWire, orchardBytes.trans sourceBytes,
    orchardSignatureBytes.trans sourceBytes, ironwoodTail, ironwoodSignature, ironwoodFirst,
    ironwoodLast, ironwoodAfterActions, ironwoodSignatureFirst, ironwoodSignatureLast,
    ironwoodTailPresent, ironwoodSignatureAt, ironwoodWire, ironwoodTailWire, ironwoodSignatureWire,
    ironwoodBytes.trans sourceBytes, ironwoodSignatureBytes.trans sourceBytes⟩
  · change roles.transactionId index scope.extract = _
    rw [scopeBytes]
  · change some (roles.authorizationDigest index scope.extract) = _
    rw [scopeBytes]

/-- Exact block decoding, occurrence selection, and a successful `assembleAt`
produce source-facing conclusions for every retained field of the returned
historical record. -/
theorem assembled_fields_from_original_block_bytes
    (roles : Roles) (raw : ByteArray) (block : Zcash.Block.Supported.View) (index : Nat)
    (v6 : Zcash.Transaction.V6.View) (transaction : Zcash.Validation.Historical.Transaction)
    (decoded : Zcash.Block.Supported.decodeExact ⟨raw, 0, raw.size⟩ = .ok block)
    (selected : block.transactions[index]? = some (.v6 v6))
    (accepted : assembleAt roles block index = .ok transaction) :
    ∃ _actual : ActualRecord roles raw block index v6 transaction,
      Zcash.Transaction.V6.encode v6.materialize =
          some (raw.extract v6.span.start v6.span.stop) ∧
        transaction.version = Int.ofNat
          (Zcash.Encoding.Fields.littleEndianValue raw v6.versionSpan.start 4 %
            Zcash.Transaction.VersionWord.overwinterFlag) ∧
          transaction.versionGroupId =
            Zcash.Encoding.Fields.littleEndianValue raw v6.groupSpan.start 4 ∧
            transaction.consensusBranchId =
              some (Zcash.Encoding.Fields.littleEndianValue raw v6.branchSpan.start 4) ∧
              transaction.lockTime =
                Zcash.Encoding.Fields.littleEndianValue raw v6.lockSpan.start 4 ∧
                transaction.expiryHeight =
                  Zcash.Encoding.Fields.littleEndianValue raw v6.expirySpan.start 4 ∧
                  transaction.overwintered = v6.version.overwintered ∧
                    transaction.rawSize = v6.span.length ∧
                      transaction.hash = roles.transactionId index
                        (raw.extract v6.span.start v6.span.stop) ∧
                        transaction.authDigest = some (roles.authorizationDigest index
                          (raw.extract v6.span.start v6.span.stop)) ∧
                          transaction.inputs = sourceTransparentInputs raw v6 ∧
                            transaction.outputs = sourceTransparentOutputs raw v6 ∧
                              transaction.joinSplits = [] ∧
                                transaction.saplingBalance = sourceSaplingBalance v6 ∧
                                  transaction.saplingSpends = sourceSaplingSpends v6 ∧
                                    transaction.saplingCommitments = sourceSaplingCommitments v6 ∧
                                      transaction.orchard = sourceComponentBundle v6.orchard ∧
                                        transaction.ironwood =
                                          sourceComponentBundle v6.ironwood := by
  have blockSource :=
    (Zcash.Block.Supported.decodeExact_view_iff ⟨raw, 0, raw.size⟩ block).mp decoded
  have actual := assembleAt_success_actualRecord_at blockSource selected accepted
  have reconstructed : Zcash.Transaction.V6.encode v6.materialize =
      some (raw.extract v6.span.start v6.span.stop) := by
    calc
      Zcash.Transaction.V6.encode v6.materialize = some (v6.span.extract v6.bytes) :=
        actual.v6_source.encode_original
      _ = some (raw.extract v6.span.start v6.span.stop) := by
        change some (v6.cursor.bytes.extract v6.span.start v6.span.stop) =
          some (raw.extract v6.span.start v6.span.stop)
        rw [actual.source_bytes]
  obtain ⟨headerVersion, headerGroup, headerBranch, headerLock, headerExpiry⟩ :=
    actual.header_readback
  exact ⟨actual, reconstructed, headerVersion, headerGroup, headerBranch, headerLock, headerExpiry,
    actual.overwintered, actual.rawSize, actual.transactionId, actual.authorizationDigest,
    actual.inputs, actual.outputs, actual.joinSplits, actual.saplingBalance, actual.saplingSpends,
    actual.saplingCommitments, actual.orchard, actual.ironwood⟩

/-- Two byte-identical V6 intervals remain distinct block occurrences.  The
external roles therefore receive their own selected ordinals even though their
exact source slices compare equal. -/
theorem duplicate_bytes_keep_distinct_occurrence_roles
    (roles : Roles) (raw : ByteArray) (block : Zcash.Block.Supported.View)
    (leftIndex rightIndex : Nat) (leftView rightView : Zcash.Transaction.V6.View)
    (leftTransaction rightTransaction : Zcash.Validation.Historical.Transaction)
    (decoded : Zcash.Block.Supported.decodeExact ⟨raw, 0, raw.size⟩ = .ok block)
    (leftSelected : block.transactions[leftIndex]? = some (.v6 leftView))
    (rightSelected : block.transactions[rightIndex]? = some (.v6 rightView))
    (leftAccepted : assembleAt roles block leftIndex = .ok leftTransaction)
    (rightAccepted : assembleAt roles block rightIndex = .ok rightTransaction)
    (distinct : leftIndex ≠ rightIndex)
    (duplicate : raw.extract leftView.span.start leftView.span.stop =
      raw.extract rightView.span.start rightView.span.stop) :
    ActualRecord roles raw block leftIndex leftView leftTransaction ∧
      ActualRecord roles raw block rightIndex rightView rightTransaction ∧
        leftIndex ≠ rightIndex ∧
          raw.extract leftView.span.start leftView.span.stop =
            raw.extract rightView.span.start rightView.span.stop ∧
          leftTransaction.hash = roles.transactionId leftIndex
            (raw.extract leftView.span.start leftView.span.stop) ∧
            rightTransaction.hash = roles.transactionId rightIndex
              (raw.extract rightView.span.start rightView.span.stop) ∧
              leftTransaction.authDigest = some (roles.authorizationDigest leftIndex
                (raw.extract leftView.span.start leftView.span.stop)) ∧
                rightTransaction.authDigest = some (roles.authorizationDigest rightIndex
                  (raw.extract rightView.span.start rightView.span.stop)) ∧
                  leftTransaction.inputs = sourceTransparentInputs raw leftView ∧
                    rightTransaction.inputs = sourceTransparentInputs raw rightView ∧
                      leftTransaction.orchard = sourceComponentBundle leftView.orchard ∧
                        rightTransaction.ironwood = sourceComponentBundle rightView.ironwood := by
  have blockSource :=
    (Zcash.Block.Supported.decodeExact_view_iff ⟨raw, 0, raw.size⟩ block).mp decoded
  have leftActual :=
    assembleAt_success_actualRecord_at blockSource leftSelected leftAccepted
  have rightActual :=
    assembleAt_success_actualRecord_at blockSource rightSelected rightAccepted
  exact ⟨leftActual, rightActual, distinct, duplicate, leftActual.transactionId,
    rightActual.transactionId, leftActual.authorizationDigest, rightActual.authorizationDigest,
    leftActual.inputs, rightActual.inputs, leftActual.orchard, rightActual.ironwood⟩

end Downstream.V6OriginalBytes
