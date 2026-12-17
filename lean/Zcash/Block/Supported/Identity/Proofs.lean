module

public import Zcash.Block.Supported.Identity.Exec
public import Zcash.Block.Supported.Proofs
public import Zcash.Commitments.TransactionMerkle.Proofs
public import Zcash.Encoding.Words.Proofs
public import Zcash.Transaction.Identity.PreV5.Proofs
public import Zcash.Transaction.Supported.LocalityProofs

@[expose] public section

namespace Zcash.Block.Supported.Identity

open Zcash.Encoding.Fields (Cursor Span)
open Zcash.Primitives.Sha256 (Interpretation)
open Zcash.Types (Hash32)

/-- The source leaf relation has exactly one ID for every source transaction. -/
theorem Leaves.length {sha : Interpretation}
    {views : List Zcash.Transaction.Supported.View} {ids : List Hash32}
    (source : Leaves sha views ids) : ids.length = views.length := by
  induction source <;> simp_all

/-- Every source leaf is in the representation-based historical identity
domain. -/
theorem Leaves.domain {sha : Interpretation}
    {views : List Zcash.Transaction.Supported.View} {ids : List Hash32}
    (source : Leaves sha views ids) : IdentityDomain views := by
  induction source with
  | nil => trivial
  | cons domain _ leaves induction => exact ⟨domain, induction⟩

/-- An indexed framed transaction selects the identity leaf at exactly the same
index. -/
theorem Leaves.at {sha : Interpretation}
    {views : List Zcash.Transaction.Supported.View} {ids : List Hash32}
    (source : Leaves sha views ids) {index : Nat} {view : Zcash.Transaction.Supported.View}
    (member : views[index]? = some view) :
    ∃ id, ids[index]? = some id ∧
      Zcash.Transaction.Identity.PreV5.IdentityDomain view ∧
      Zcash.Transaction.Identity.PreV5.Identity sha (view.span.extract view.cursor.bytes) id := by
  induction source generalizing index with
  | nil => simp at member
  | @cons sourceView sourceViews sourceId sourceIds domain identity leaves induction =>
      cases index with
      | zero =>
          have same : sourceView = view := by simpa using member
          exact ⟨sourceId, by simp, same ▸ domain, same ▸ identity⟩
      | succ index =>
          obtain ⟨id, found, domain, source⟩ := induction (by simpa using member)
          exact ⟨id, by simpa using found, domain, source⟩

/-- Relate the relational ordered leaves to the executable two-SHA identity
calculation without defining the source relation by execution. -/
theorem Leaves.identified_iff (sha : Interpretation)
    (views : List Zcash.Transaction.Supported.View) (ids : List Hash32) :
    Leaves sha views ids ↔
      IdentityDomain views ∧ ids = views.map (fun view =>
        Zcash.Transaction.Identity.PreV5.identify sha (view.span.extract view.cursor.bytes)) := by
  constructor
  · intro source
    induction source with
    | nil => exact ⟨trivial, rfl⟩
    | cons domain identity leaves induction =>
        obtain ⟨domains, identified⟩ := induction
        have head := (Zcash.Transaction.Identity.PreV5.identify_iff _ _ _).mpr identity
        exact ⟨⟨domain, domains⟩, by simp [head, identified]⟩
  · rintro ⟨domain, equal⟩
    subst ids
    induction views with
    | nil => exact .nil
    | cons view views induction =>
        obtain ⟨head, tail⟩ := domain
        exact .cons head ((Zcash.Transaction.Identity.PreV5.identify_iff _ _ _).mp rfl)
          (induction tail)

/-- `fromView` realizes the independent ordered-leaf and tree source relations
whenever its view has an exact supported block framing witness. -/
theorem fromView_source (sha : Interpretation) (cursor : Cursor)
    (view : Zcash.Block.Supported.View) (domain : IdentityDomain view.transactions)
    (wire : Zcash.Block.Supported.ViewWireSpec cursor view
      { cursor with position := cursor.limit }) :
    Source sha cursor (fromView sha view domain) view := by
  unfold Source
  dsimp [fromView, summarize]
  refine ⟨wire, ?_, ?_, rfl, ?_⟩
  · apply (Leaves.identified_iff sha view.transactions _).mpr
    exact ⟨domain, by simp [preimages]⟩
  · exact (Zcash.Commitments.TransactionMerkle.reduce_iff sha _ _).mpr rfl
  · exact Zcash.Commitments.TransactionMerkle.duplicateIds_iff_not_nodup _

private theorem bool_eq_of_true_iff {left right : Bool} (agree : left = true ↔ right = true) :
    left = right := by
  cases left <;> cases right <;> simp_all

/-- Every source result is the executable result for its source view. -/
theorem Source.fromView_eq {sha : Interpretation} {cursor : Cursor} {result : Result}
    {view : Zcash.Block.Supported.View} (source : Source sha cursor result view)
    (domain : IdentityDomain view.transactions) :
    fromView sha view domain = result := by
  cases result with
  | mk ids root mutated matched duplicateIds =>
      obtain ⟨_, leaves, tree, headerMatch, duplicates⟩ := source
      have idsEq : ids = view.transactions.map (fun transaction =>
          Zcash.Transaction.Identity.PreV5.identify sha
            (transaction.span.extract transaction.cursor.bytes)) :=
        ((Leaves.identified_iff sha view.transactions ids).mp leaves).2
      subst ids
      let actualIds := view.transactions.map (fun transaction =>
        Zcash.Transaction.Identity.PreV5.identify sha
          (transaction.span.extract transaction.cursor.bytes))
      have treeEq : Zcash.Commitments.TransactionMerkle.reduce sha actualIds = ⟨root, mutated⟩ :=
        (Zcash.Commitments.TransactionMerkle.reduce_iff sha _ _).mp tree
      have headerEq : decide (root = view.header.merkleRoot) = matched := headerMatch.symm
      have duplicateEq : Zcash.Commitments.TransactionMerkle.duplicateIds actualIds = duplicateIds :=
        bool_eq_of_true_iff ((Zcash.Commitments.TransactionMerkle.duplicateIds_iff_not_nodup _).trans
          duplicates.symm)
      have values : (preimages view).map (Zcash.Transaction.Identity.PreV5.identify sha) = actualIds := by
        simp only [preimages, actualIds, List.map_map, Function.comp_def]
      change summarize view.header.merkleRoot ((preimages view).map _)
        (Zcash.Commitments.TransactionMerkle.reduce sha ((preimages view).map _)) = _
      rw [values, treeEq]
      simp only [summarize, headerEq, duplicateEq, actualIds]

/-- Exact supported decoding followed by source-derived identity/tree reduction
has precisely `Source` as its result meaning. -/
theorem decodeExact_iff (sha : Interpretation) (cursor : Cursor) (result : Result)
    (view : Zcash.Block.Supported.View) :
    decodeExact sha cursor = .ok (result, view) ↔ Source sha cursor result view := by
  constructor
  · intro decoded
    cases parsed : Zcash.Block.Supported.decodeExact cursor with
    | error error => simp [decodeExact, parsed] at decoded
    | ok actualView =>
        by_cases domain : IdentityDomain actualView.transactions
        · have equal : (fromView sha actualView domain, actualView) = (result, view) := by
            simpa [decodeExact, parsed, domain] using decoded
          obtain ⟨resultEq, viewEq⟩ := Prod.mk.inj equal
          subst view
          subst result
          exact fromView_source sha cursor actualView domain
            ((Zcash.Block.Supported.decodeExact_view_iff _ _).mp parsed)
        · simp [decodeExact, parsed, domain] at decoded
  · intro source
    have parsed : Zcash.Block.Supported.decodeExact cursor = .ok view :=
      (Zcash.Block.Supported.decodeExact_view_iff _ _).mpr source.1
    have domain : IdentityDomain view.transactions := source.2.1.domain
    have resultEq := source.fromView_eq domain
    simp [decodeExact, parsed, domain, resultEq]

/-- Header matching is exactly equality between the decoded header root and the
source-derived transaction-tree root. -/
theorem matchesHeader_iff {sha : Interpretation} {cursor : Cursor} {result : Result}
    {view : Zcash.Block.Supported.View} (source : Source sha cursor result view) :
    result.matchesHeader = true ↔ result.root = view.header.merkleRoot := by
  obtain ⟨_, _, _, headerMatch, _⟩ := source
  rw [headerMatch]
  simp

/-- Comparison with the decoded root is exactly comparison with the original
32 header bytes at offsets 36 through 68 in the bounded payload. -/
theorem matchesHeader_wire_iff {sha : Interpretation} {cursor : Cursor} {result : Result}
    {view : Zcash.Block.Supported.View} (source : Source sha cursor result view) :
    result.matchesHeader = true ↔
      result.root.toWireBytes = cursor.bytes.extract (cursor.position + 36) (cursor.position + 68) := by
  obtain ⟨_, _, _, _, header, _, _⟩ := source.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, versionWire, parentWire, merkleWire, _⟩ := header
  have headerBytes := Zcash.Encoding.Words.Hash32WireSpec.source_extract_eq_toWireBytes merkleWire
  obtain ⟨_, versionValue, _⟩ := versionWire
  obtain ⟨_, parentValue, _⟩ := parentWire
  obtain ⟨_, merkleValue, _⟩ := merkleWire
  rw [parentValue.1.bytes_eq, versionValue.1.bytes_eq, merkleValue.1.position_eq,
    parentValue.1.position_eq, versionValue.1.position_eq] at headerBytes
  change cursor.bytes.extract (cursor.position + 36) (cursor.position + 68) =
    view.header.merkleRoot.toWireBytes at headerBytes
  rw [headerBytes, matchesHeader_iff source]
  constructor
  · intro equal
    rw [equal]
  · intro equal
    have decoded := congrArg Hash32.ofWireBytes equal
    simpa using decoded

/-- Duplicate-ID status is the independent transaction-hash uniqueness
observation, not the historical tail-mutation bit. -/
theorem Source.duplicateIds_iff {sha : Interpretation} {cursor : Cursor} {result : Result}
    {view : Zcash.Block.Supported.View} (source : Source sha cursor result view) :
    result.duplicateIds = true ↔ ¬ result.ids.Nodup :=
  source.2.2.2.2

/-- The source result preserves framing cardinality: one leaf per original
transaction occurrence. -/
theorem Source.length {sha : Interpretation} {cursor : Cursor} {result : Result}
    {view : Zcash.Block.Supported.View} (source : Source sha cursor result view) :
    result.ids.length = view.transactions.length :=
  source.2.1.length

/-- The framing relation retains ordered, adjacent source transaction intervals;
the identity path never reorders those intervals. -/
theorem Source.coverage {sha : Interpretation} {cursor : Cursor} {result : Result}
    {view : Zcash.Block.Supported.View} (source : Source sha cursor result view) :
    Zcash.Block.Framing.Covers view.span.start
      (view.header.span :: view.countSpan ::
        view.transactions.map Zcash.Transaction.Supported.View.span) view.span.stop :=
  source.1.coverage

/-- An indexed source leaf is an exact pre-V5 identity over the grammar-derived
restricted transaction cursor, with no caller-provided extent. -/
theorem Source.transaction_at {sha : Interpretation} {cursor : Cursor} {result : Result}
    {view : Zcash.Block.Supported.View} (source : Source sha cursor result view)
    {index : Nat} {transaction : Zcash.Transaction.Supported.View}
    (member : view.transactions[index]? = some transaction) :
    ∃ id, result.ids[index]? = some id ∧
      Zcash.Transaction.Identity.PreV5.ExactIdentity sha (transactionCursor transaction) id
        (transactionView transaction) ∧
      (transactionCursor transaction).bytes = cursor.bytes ∧
      Zcash.Transaction.Identity.PreV5.originalBytes (transactionCursor transaction) =
        transaction.span.extract cursor.bytes := by
  obtain ⟨id, found, domain, leaf⟩ := source.2.1.at member
  obtain ⟨transactionWire, bytes, _, _⟩ := source.1.transaction_at member
  have restricted : Zcash.Transaction.Supported.ViewWireSpec
      (transactionCursor transaction) (transactionView transaction)
      { transactionCursor transaction with position := (transactionCursor transaction).limit } := by
    simpa only [transactionCursor, transactionView, Zcash.Transaction.Supported.View.next] using
      transactionWire.restrict_exact
  have restrictedDomain :
      Zcash.Transaction.Identity.PreV5.IdentityDomain (transactionView transaction) := by
    simpa only [transactionView,
      Zcash.Transaction.Identity.PreV5.identityDomain_withCursor] using domain
  have identity : Zcash.Transaction.Identity.PreV5.Identity sha
      (Zcash.Transaction.Identity.PreV5.originalBytes (transactionCursor transaction)) id := by
    simpa only [Zcash.Transaction.Identity.PreV5.originalBytes, transactionCursor, Span.extract,
      transactionWire.start_eq] using leaf
  refine ⟨id, found, ⟨restrictedDomain, restricted, identity⟩, bytes, ?_⟩
  calc
    Zcash.Transaction.Identity.PreV5.originalBytes (transactionCursor transaction) =
        transaction.span.extract transaction.cursor.bytes := by
          simp only [Zcash.Transaction.Identity.PreV5.originalBytes, transactionCursor, Span.extract,
            transactionWire.start_eq]
    _ = transaction.span.extract cursor.bytes := by rw [bytes]
end Zcash.Block.Supported.Identity
