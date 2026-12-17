module

public import Zcash.Block.Supported.Identity.Proofs
public import Zcash.Validation.Historical.SupportedBlockProjectionProofs
public import Zcash.Validation.Historical.SupportedIdentityExec

@[expose] public section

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

/-- Reusing DTO hashes realizes the independent supported-byte identity source
relation only under the explicit historical representation domain. -/
theorem source_identity_result {sha : Interpretation} {callbacks : Callbacks}
    {cursor : Cursor} {block : Zcash.Primitives.Historical.Block}
    {view : Zcash.Block.Supported.View}
    (source : Zcash.Validation.Historical.SupportedBlockProjection.SourceSupportedBlockFields
      (projectionDigests sha callbacks) cursor block view)
    (domain : Zcash.Block.Supported.Identity.IdentityDomain view.transactions) :
    Zcash.Block.Supported.Identity.Source sha cursor
      (Zcash.Block.Supported.Identity.summarize view.header.merkleRoot
        (block.transactions.map (·.hash))
        (Zcash.Commitments.TransactionMerkle.reduce sha (block.transactions.map (·.hash)))) view := by
  have idsEq := source_ids_eq_preimages source
  rw [idsEq]
  simpa [Zcash.Block.Supported.Identity.fromView] using
    Zcash.Block.Supported.Identity.fromView_source sha cursor view domain source.1

/-- The single-view historical assembly has exactly the retained projection and
pre-V5 identity source meanings. -/
theorem fromView_iff (sha : Interpretation) (callbacks : Callbacks) (cursor : Cursor)
    (result : Zcash.Block.Supported.Identity.Result)
    (block : Zcash.Primitives.Historical.Block) (view : Zcash.Block.Supported.View)
    (domain : Zcash.Block.Supported.Identity.IdentityDomain view.transactions)
    (wire : Zcash.Block.Supported.ViewWireSpec cursor view
      { cursor with position := cursor.limit }) :
    fromView sha callbacks view domain = .ok (result, block) ↔
      Source sha callbacks cursor result block view := by
  constructor
  · intro assembled
    cases projected : Zcash.Validation.Historical.SupportedBlockProjection.fromView
        (projectionDigests sha callbacks) view with
    | error error => simp [fromView, projected, Except.mapError] at assembled
    | ok actualBlock =>
        obtain ⟨fields, blockEq⟩ :=
          (Zcash.Validation.Historical.SupportedBlockProjection.fromView_iff
            (projectionDigests sha callbacks) cursor { cursor with position := cursor.limit }
            actualBlock view wire).mp projected
        have projectionSource :
            Zcash.Validation.Historical.SupportedBlockProjection.SourceSupportedBlockFields
              (projectionDigests sha callbacks) cursor actualBlock view :=
          ⟨wire, fields, blockEq⟩
        have equal :
            (Zcash.Block.Supported.Identity.summarize view.header.merkleRoot
              (actualBlock.transactions.map (·.hash))
              (Zcash.Commitments.TransactionMerkle.reduce sha
                (actualBlock.transactions.map (·.hash))), actualBlock) = (result, block) := by
          simpa [fromView, projected, Except.mapError] using assembled
        obtain ⟨resultEq, blockEq⟩ := Prod.mk.inj equal
        cases blockEq
        cases resultEq
        exact ⟨source_identity_result projectionSource domain, projectionSource⟩
  · intro source
    obtain ⟨_, fields, blockEq⟩ := source.2
    have projected : Zcash.Validation.Historical.SupportedBlockProjection.fromView
        (projectionDigests sha callbacks) view = .ok block :=
      (Zcash.Validation.Historical.SupportedBlockProjection.fromView_iff
        (projectionDigests sha callbacks) cursor { cursor with position := cursor.limit }
        block view wire).mpr ⟨fields, blockEq⟩
    have actualIdentity := source_identity_result
      (⟨wire, fields, blockEq⟩ :
        Zcash.Validation.Historical.SupportedBlockProjection.SourceSupportedBlockFields
          (projectionDigests sha callbacks) cursor block view) domain
    have actualEq :
        Zcash.Block.Supported.Identity.fromView sha view domain =
          Zcash.Block.Supported.Identity.summarize view.header.merkleRoot
            (block.transactions.map (·.hash))
            (Zcash.Commitments.TransactionMerkle.reduce sha
              (block.transactions.map (·.hash))) :=
      actualIdentity.fromView_eq domain
    have sourceEq : Zcash.Block.Supported.Identity.fromView sha view domain = result :=
      source.1.fromView_eq domain
    have resultEq :
        Zcash.Block.Supported.Identity.summarize view.header.merkleRoot
          (block.transactions.map (·.hash))
          (Zcash.Commitments.TransactionMerkle.reduce sha
            (block.transactions.map (·.hash))) = result :=
      actualEq.symm.trans sourceEq
    simpa [fromView, projected, Except.mapError] using
      congrArg (fun identity => (identity, block)) resultEq

/-- The combined historical DTO and supported-byte identity decoder has exactly
its two independent source meanings over the same exact supported view. -/
theorem decodeExact_iff (sha : Interpretation) (callbacks : Callbacks) (cursor : Cursor)
    (result : Zcash.Block.Supported.Identity.Result)
    (block : Zcash.Primitives.Historical.Block) (view : Zcash.Block.Supported.View) :
    decodeExact sha callbacks cursor = .ok (result, block, view) ↔
      Source sha callbacks cursor result block view := by
  constructor
  · intro decoded
    cases framed : Zcash.Block.Supported.decodeExact cursor with
    | error error => simp [decodeExact, framed] at decoded
    | ok actualView =>
        by_cases domain : Zcash.Block.Supported.Identity.IdentityDomain actualView.transactions
        · cases assembled : fromView sha callbacks actualView domain with
          | error error => simp [decodeExact, framed, domain, assembled] at decoded
          | ok pair =>
              obtain ⟨actualResult, actualBlock⟩ := pair
              have assembledSource := (fromView_iff sha callbacks cursor actualResult actualBlock actualView
                domain ((Zcash.Block.Supported.decodeExact_view_iff _ _).mp framed)).mp assembled
              have equal : (actualResult, actualBlock, actualView) = (result, block, view) := by
                simpa [decodeExact, framed, domain, assembled] using decoded
              obtain ⟨resultEq, remaining⟩ := Prod.mk.inj equal
              obtain ⟨blockEq, viewEq⟩ := Prod.mk.inj remaining
              cases viewEq
              cases blockEq
              cases resultEq
              exact assembledSource
        · simp [decodeExact, framed, domain] at decoded
  · intro source
    have framed : Zcash.Block.Supported.decodeExact cursor = .ok view :=
      (Zcash.Block.Supported.decodeExact_view_iff _ _).mpr source.1.1
    have domain : Zcash.Block.Supported.Identity.IdentityDomain view.transactions :=
      source.1.2.1.domain
    have assembled := (fromView_iff sha callbacks cursor result block view domain source.1.1).mpr source
    simp [decodeExact, framed, domain, assembled]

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
      Zcash.Transaction.Identity.PreV5.IdentityDomain sourceView ∧
      Zcash.Transaction.Identity.PreV5.Identity sha
        (Zcash.Validation.Historical.LegacyProjection.originalBytes
          (Zcash.Validation.Historical.SupportedBlockProjection.restrictedCursor sourceView)) id := by
  obtain ⟨blockWire, fields, _⟩ := source.2
  obtain ⟨transaction, transactionAt, transactionSource⟩ := fields.at indexed
  obtain ⟨id, idAt, domain, leaf⟩ := source.1.2.1.at indexed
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
  refine ⟨id, transaction, idAt, transactionAt, ?_, rawSize, restricted, domain, identity⟩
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
