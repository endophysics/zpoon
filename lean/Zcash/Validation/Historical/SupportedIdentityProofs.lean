import Zcash.Block.Supported.Identity.Proofs
import Zcash.Validation.Historical.SupportedBlockProjectionProofs
import Zcash.Validation.Historical.SupportedIdentityExec

namespace Zcash.Validation.Historical.SupportedIdentity

open Zcash.Encoding.Fields (Cursor)
open Zcash.Primitives.Sha256 (Interpretation)
open Zcash.Types (Hash32)

attribute [local simp] Functor.map Except.map

/-- The pure specification's composition is extensionally the executable
pre-V5 identity used by the projection runtime. -/
theorem transactionId_eq_identify (sha : Interpretation) (bytes : ByteArray) :
    transactionId sha bytes = Zcash.Transaction.Identity.PreV5.identify sha bytes := rfl

/-- The existing DTO traversal preserves the same ordered pre-V5 identities as
the original transaction spans. -/
theorem projection_ids_eq_preimages {sha : Interpretation} {callbacks : Callbacks}
    {views : List Zcash.Transaction.Supported.View}
    {transactions : List Zcash.Validation.Historical.Transaction}
    (source : Zcash.Validation.Historical.SupportedBlockProjection.TransactionFields
      (projectionDigests sha callbacks) views transactions) :
    transactions.map (·.hash) = views.map (fun view =>
      Zcash.Transaction.Identity.PreV5.identify sha (view.span.extract view.cursor.bytes)) := by
  induction source with
  | nil => rfl
  | @cons sourceView sourceViews sourceTransaction sourceTransactions field fields induction =>
      obtain ⟨preimage, transactionHash, _⟩ :=
        Zcash.Validation.Historical.SupportedBlockProjection.transaction_binding field
      have head : sourceTransaction.hash =
          Zcash.Transaction.Identity.PreV5.identify sha
            (sourceView.span.extract sourceView.cursor.bytes) := by
        rw [transactionHash, ← preimage]
        rfl
      simp only [List.map_cons, head, induction]

/-- Lift the per-transaction DTO identity binding to the complete framed block
without recomputing transaction hashes. -/
theorem source_ids_eq_preimages {sha : Interpretation} {callbacks : Callbacks}
    {cursor : Cursor} {block : Zcash.Primitives.Historical.Block}
    {view : Zcash.Block.Supported.View}
    (source : Zcash.Validation.Historical.SupportedBlockProjection.SourceSupportedBlockFields
      (projectionDigests sha callbacks) cursor block view) :
    block.transactions.map (·.hash) =
      (Zcash.Block.Supported.Identity.preimages view).map
        (Zcash.Transaction.Identity.PreV5.identify sha) := by
  obtain ⟨_, fields, _⟩ := source
  simpa only [Zcash.Block.Supported.Identity.preimages, List.map_map, Function.comp_def] using
    projection_ids_eq_preimages fields

/-- Reusing DTO hashes still realizes the independent supported-byte identity
source relation, because every retained DTO hash is tied to the same source
interval. -/
theorem source_identity_result {sha : Interpretation} {callbacks : Callbacks}
    {cursor : Cursor} {block : Zcash.Primitives.Historical.Block}
    {view : Zcash.Block.Supported.View}
    (source : Zcash.Validation.Historical.SupportedBlockProjection.SourceSupportedBlockFields
      (projectionDigests sha callbacks) cursor block view) :
    Zcash.Block.Supported.Identity.Source sha cursor
      (Zcash.Block.Supported.Identity.summarize view.header.merkleRoot
        (block.transactions.map (·.hash))
        (Zcash.Commitments.TransactionMerkle.reduce sha (block.transactions.map (·.hash)))) view := by
  have idsEq := source_ids_eq_preimages source
  rw [idsEq]
  simpa [Zcash.Block.Supported.Identity.fromView] using
    Zcash.Block.Supported.Identity.fromView_source sha cursor view source.1

/-- The combined historical DTO and supported-byte identity decoder has exactly
its two independent source meanings over the same exact supported view. -/
theorem decodeExact_iff (sha : Interpretation) (callbacks : Callbacks) (cursor : Cursor)
    (result : Zcash.Block.Supported.Identity.Result)
    (block : Zcash.Primitives.Historical.Block) (view : Zcash.Block.Supported.View) :
    decodeExact sha callbacks cursor = .ok (result, block, view) ↔
      Source sha callbacks cursor result block view := by
  constructor
  · intro decoded
    cases projected : Zcash.Validation.Historical.SupportedBlockProjection.decodeExact
        (projectionDigests sha callbacks) cursor with
    | error error => simp [decodeExact, projected] at decoded
    | ok pair =>
        obtain ⟨actualBlock, actualView⟩ := pair
        have projectionSource :=
          (Zcash.Validation.Historical.SupportedBlockProjection.decodeExact_iff
            (projectionDigests sha callbacks) cursor actualBlock actualView).mp projected
        have identitySource := source_identity_result projectionSource
        have equal :
            (Zcash.Block.Supported.Identity.summarize actualView.header.merkleRoot
              (actualBlock.transactions.map (·.hash))
              (Zcash.Commitments.TransactionMerkle.reduce sha
                (actualBlock.transactions.map (·.hash))), actualBlock, actualView) =
              (result, block, view) := by
          simpa [decodeExact, projected] using decoded
        obtain ⟨resultEq, remaining⟩ := Prod.mk.inj equal
        obtain ⟨blockEq, viewEq⟩ := Prod.mk.inj remaining
        cases viewEq
        cases blockEq
        cases resultEq
        exact ⟨identitySource, projectionSource⟩
  · intro source
    have projected : Zcash.Validation.Historical.SupportedBlockProjection.decodeExact
        (projectionDigests sha callbacks) cursor = .ok (block, view) :=
      (Zcash.Validation.Historical.SupportedBlockProjection.decodeExact_iff
        (projectionDigests sha callbacks) cursor block view).mpr source.2
    have projectedResult := source_identity_result source.2
    have resultEq :
        Zcash.Block.Supported.Identity.summarize view.header.merkleRoot
          (block.transactions.map (·.hash))
          (Zcash.Commitments.TransactionMerkle.reduce sha (block.transactions.map (·.hash))) =
          result :=
      projectedResult.fromView_eq.symm.trans source.1.fromView_eq
    simp [decodeExact, projected, resultEq]

/-- Every historical DTO transaction hash is the same ordered source identity
leaf used by the tree; its retained byte size is the same restricted source
interval. -/
theorem Source.transaction_dto {sha : Interpretation} {callbacks : Callbacks}
    {cursor : Cursor} {result : Zcash.Block.Supported.Identity.Result}
    {block : Zcash.Primitives.Historical.Block} {view : Zcash.Block.Supported.View}
    (source : Source sha callbacks cursor result block view)
    {index : Nat} {sourceView : Zcash.Transaction.Supported.View}
    (indexed : view.transactions[index]? = some sourceView) :
    ∃ id transaction, result.ids[index]? = some id ∧
      block.transactions[index]? = some transaction ∧ transaction.hash = id ∧
      transaction.rawSize =
        (Zcash.Validation.Historical.LegacyProjection.originalBytes
          (Zcash.Validation.Historical.SupportedBlockProjection.restrictedCursor sourceView)).size ∧
      Zcash.Transaction.Supported.ViewWireSpec
        (Zcash.Validation.Historical.SupportedBlockProjection.restrictedCursor sourceView)
        (Zcash.Validation.Historical.SupportedBlockProjection.restrictedView sourceView)
        { Zcash.Validation.Historical.SupportedBlockProjection.restrictedCursor sourceView with
          position :=
            (Zcash.Validation.Historical.SupportedBlockProjection.restrictedCursor sourceView).limit } ∧
      Zcash.Transaction.Identity.PreV5.Identity sha
        (Zcash.Validation.Historical.LegacyProjection.originalBytes
          (Zcash.Validation.Historical.SupportedBlockProjection.restrictedCursor sourceView)) id := by
  obtain ⟨blockWire, fields, _⟩ := source.2
  obtain ⟨transaction, transactionAt, transactionSource⟩ := fields.at indexed
  obtain ⟨id, idAt, leaf⟩ := source.1.2.1.at indexed
  have restricted :=
    Zcash.Validation.Historical.SupportedBlockProjection.restrictedView_wire_of_block blockWire indexed
  obtain ⟨originalBytes, transactionHash, rawSize⟩ :=
    Zcash.Validation.Historical.SupportedBlockProjection.transaction_binding transactionSource
  have identity : Zcash.Transaction.Identity.PreV5.Identity sha
      (Zcash.Validation.Historical.LegacyProjection.originalBytes
        (Zcash.Validation.Historical.SupportedBlockProjection.restrictedCursor sourceView)) id := by
    rw [← originalBytes]
    exact leaf
  have identified : Zcash.Transaction.Identity.PreV5.identify sha
      (Zcash.Validation.Historical.LegacyProjection.originalBytes
        (Zcash.Validation.Historical.SupportedBlockProjection.restrictedCursor sourceView)) = id :=
    (Zcash.Transaction.Identity.PreV5.identify_iff _ _ _).mpr identity
  refine ⟨id, transaction, idAt, transactionAt, ?_, rawSize, restricted, identity⟩
  calc
    transaction.hash = (projectionDigests sha callbacks).transactionId
        (Zcash.Validation.Historical.LegacyProjection.originalBytes
          (Zcash.Validation.Historical.SupportedBlockProjection.restrictedCursor sourceView)) :=
      transactionHash
    _ = id := by simpa [projectionDigests, transactionId_eq_identify] using identified

/-- Native/provider observations are compared only after pure derivation. This
is intentionally not a premise of `Source` or of the source/execution theorem. -/
theorem compareEvidence_iff (observed : Hash32 × Bool)
    (result : Zcash.Block.Supported.Identity.Result) :
    compareEvidence observed result = true ↔ observed = (result.root, result.mutated) := by
  simp [compareEvidence]

/-- Exact factorization of the existing total header primitive: the scoped
Merkle portion is only its root/mutation and receipt conjuncts. -/
theorem sourceHeaderPrimitive_iff (primitives : Zcash.Primitives.Historical.HistoricalPrimitives)
    (context : Zcash.Primitives.Historical.NativeBlockContext)
    (receipt : Zcash.Primitives.Historical.Receipt) :
    Zcash.Primitives.Historical.SourceHeaderPrimitive primitives context receipt ↔
      primitives.equihash context ∧
      (∃ target, Zcash.Header.Compact.decodeCompact context.block.nBits = some target ∧ 0 < target ∧
        target ≤ context.profile.consensus.pow.powLimit ∧ context.block.hash.value ≤ target) ∧
      SourceHeaderPrimitiveMerklePortion primitives.merkle context receipt ∧
      receipt.sigops = primitives.legacySigops context.raw := by
  constructor
  · rintro ⟨equihash, target, merkle, receiptRoot, mutated, sigops⟩
    exact ⟨equihash, target, ⟨merkle, receiptRoot, mutated⟩, sigops⟩
  · rintro ⟨equihash, target, ⟨merkle, receiptRoot, mutated⟩, sigops⟩
    exact ⟨equihash, target, merkle, receiptRoot, mutated, sigops⟩

/-- The partial supported-byte operation yields precisely the derived tree
observation on a successful supported source payload, without requiring
unrelated historical projection callbacks. -/
theorem supportedMerkle_from_source {sha : Interpretation} {callbacks : Callbacks}
    {raw : ByteArray} {result : Zcash.Block.Supported.Identity.Result}
    {block : Zcash.Primitives.Historical.Block} {view : Zcash.Block.Supported.View}
    (source : Source sha callbacks ⟨raw, 0, raw.size⟩ result block view) :
    supportedMerkle sha raw = some (result.root, result.mutated) := by
  have decoded := (Zcash.Block.Supported.Identity.decodeExact_iff sha
    ⟨raw, 0, raw.size⟩ result view).mpr source.1
  simp [supportedMerkle, decoded]

/-- On a successful supported payload, the opt-in provider update selects the
derived operation rather than its delegated provider branch. -/
theorem withSupportedMerkle_from_source
    (primitives : Zcash.Primitives.Historical.HistoricalPrimitives)
    {sha : Interpretation} {callbacks : Callbacks} {raw : ByteArray}
    {result : Zcash.Block.Supported.Identity.Result}
    {block : Zcash.Primitives.Historical.Block} {view : Zcash.Block.Supported.View}
    (source : Source sha callbacks ⟨raw, 0, raw.size⟩ result block view) :
    (withSupportedMerkle sha primitives).merkle raw = (result.root, result.mutated) := by
  simp [withSupportedMerkle, supportedMerkle_from_source source]

/-- A matching, unmutated supported-byte result supplies exactly the Merkle
portion of `SourceHeaderPrimitive` for the opt-in provider record. Equihash,
target/PoW, sigops, and native parsing stay outside this theorem. -/
theorem withSupportedMerkle_portion_from_source
    (primitives : Zcash.Primitives.Historical.HistoricalPrimitives)
    {sha : Interpretation} {callbacks : Callbacks} {raw : ByteArray}
    {result : Zcash.Block.Supported.Identity.Result}
    {block : Zcash.Primitives.Historical.Block} {view : Zcash.Block.Supported.View}
    {context : Zcash.Primitives.Historical.NativeBlockContext}
    {receipt : Zcash.Primitives.Historical.Receipt}
    (source : Source sha callbacks ⟨raw, 0, raw.size⟩ result block view)
    (matched : result.matchesHeader = true) (unmutated : result.mutated = false)
    (rawEq : context.raw = raw) (blockEq : context.block = block)
    (receiptRoot : receipt.merkleRoot = some context.block.merkleRoot)
    (receiptMutated : receipt.mutated = false) :
    SourceHeaderPrimitiveMerklePortion (withSupportedMerkle sha primitives).merkle context receipt := by
  have rootMatchesView : result.root = view.header.merkleRoot :=
    (Zcash.Block.Supported.Identity.matchesHeader_iff source.1).mp matched
  have header :=
    Zcash.Validation.Historical.SupportedBlockProjection.header_binding source.2
  have rootMatchesBlock : result.root = block.merkleRoot :=
    rootMatchesView.trans header.2.2.2.2.2.1.symm
  refine ⟨?_, receiptRoot, receiptMutated⟩
  rw [rawEq, blockEq, withSupportedMerkle_from_source primitives source,
    rootMatchesBlock, unmutated]

/-- The same root/mutation fact is available for callers that deliberately use
the partial operation instead of an opt-in provider update. -/
theorem supportedMerklePortion_from_source
    {sha : Interpretation} {callbacks : Callbacks} {raw : ByteArray}
    {result : Zcash.Block.Supported.Identity.Result}
    {block : Zcash.Primitives.Historical.Block} {view : Zcash.Block.Supported.View}
    {context : Zcash.Primitives.Historical.NativeBlockContext}
    (source : Source sha callbacks ⟨raw, 0, raw.size⟩ result block view)
    (matched : result.matchesHeader = true) (unmutated : result.mutated = false)
    (rawEq : context.raw = raw) (blockEq : context.block = block) :
    SupportedMerklePortion (supportedMerkle sha) context := by
  have rootMatchesView : result.root = view.header.merkleRoot :=
    (Zcash.Block.Supported.Identity.matchesHeader_iff source.1).mp matched
  have header :=
    Zcash.Validation.Historical.SupportedBlockProjection.header_binding source.2
  have rootMatchesBlock : result.root = block.merkleRoot :=
    rootMatchesView.trans header.2.2.2.2.2.1.symm
  unfold SupportedMerklePortion
  rw [rawEq, blockEq, supportedMerkle_from_source source, rootMatchesBlock, unmutated]

end Zcash.Validation.Historical.SupportedIdentity
