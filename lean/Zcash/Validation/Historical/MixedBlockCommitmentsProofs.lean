module

public import Zcash.Validation.Historical.MixedBlockCommitmentsExec
public import Zcash.Validation.Historical.MixedBlockProjectionProofs
public import Zcash.Validation.Historical.SupportedIdentityProofs
public import Zcash.Commitments.AuthorizationMerkle.Proofs
public import Zcash.Transaction.Digest.V6.EffectProperties

@[expose] public section

namespace Zcash.Validation.Historical.MixedBlockCommitments

open Zcash.Encoding.Fields (Cursor)
open Zcash.Primitives.Sha256 (Interpretation)
open Zcash.Types (Hash32)
open MixedBlockProjection (Projection Plan PlannedTransaction TransactionSource)

attribute [local simp] bind pure Except.bind Except.pure Except.mapError

/-- Reduced roots refer to the unchanged projection, not to independent
transaction or authorization lists. -/
theorem fromProjection_sound (sha : Interpretation) (blake : Zcash.Primitives.Blake2b256.Interpretation)
    {projection : Projection} {result : Result} (success : fromProjection sha blake projection = .ok result) :
    result.projection = projection ∧
      Zcash.Commitments.TransactionMerkle.TreeSpec sha result.projection.transactionLeaves result.transactionTree ∧
      Zcash.Commitments.AuthorizationMerkle.TreeSpec blake result.projection.authorizationLeaves result.authorizationRoot := by
  cases reduced : Zcash.Commitments.AuthorizationMerkle.reduce blake projection.authorizationLeaves
      maxPaddedLeaves with
  | error error =>
      simp [fromProjection, reduced, Except.mapError, Except.bind] at success
  | ok root =>
      have eq : ⟨projection, Zcash.Commitments.TransactionMerkle.reduce sha projection.transactionLeaves,
          root⟩ = result := by
        simpa [fromProjection, reduced, Except.mapError, Except.bind] using success
      subst result
      exact ⟨rfl, Zcash.Commitments.TransactionMerkle.treeSpec_reduce sha _,
        Zcash.Commitments.AuthorizationMerkle.reduce_sound blake _ _ reduced⟩

/-- The complete exact construction establishes both independent roots for
one source-related projection. -/
theorem decodeExact_sound (sha : Interpretation) (blake : Zcash.Primitives.Blake2b256.Interpretation)
    {cursor : Cursor} {result : Result} (success : decodeExact sha blake cursor = .ok result) :
    Source sha blake cursor result := by
  cases planned : MixedBlockProjection.planExact cursor with
  | error error =>
      simp [decodeExact, planned, Except.mapError, Except.bind] at success
  | ok plan =>
      cases checked : checkCount plan.view.transactions.length with
      | error error =>
          simp [decodeExact, planned, checked, Except.mapError, Except.bind] at success
      | ok _ =>
          have reduced : fromProjection sha blake (plan.project sha blake) = .ok result := by
            simpa [decodeExact, planned, checked, Except.mapError, Except.bind] using success
          obtain ⟨eq, transactions, authorization⟩ := fromProjection_sound sha blake reduced
          exact ⟨eq.symm ▸ MixedBlockProjection.planExact_project_source sha blake planned,
            transactions, authorization⟩

/-- The nonempty count check bounds literal power-of-two pad allocation. -/
theorem paddedLength_le (leaves : List Hash32) (bounded : leaves.length ≤ maxPaddedLeaves) :
    Zcash.Commitments.AuthorizationMerkle.paddedLength leaves ≤ maxPaddedLeaves :=
  Nat.nextPowerOfTwo_le bounded (by decide)

/-- Framing and the guard witnesses suffice for construction under the two
interpreted hashes; neither a successful decode nor either result is assumed. -/
theorem decodeExact_complete (sha : Interpretation) (blake : Zcash.Primitives.Blake2b256.Interpretation)
    {cursor : Cursor} (domain : ConstructionDomain cursor) :
    ∃ result, decodeExact sha blake cursor = .ok result ∧ Source sha blake cursor result := by
  obtain ⟨plan, wire, framed, nonempty, bounded⟩ := domain
  let projection := plan.project sha blake
  have planned := MixedBlockProjection.planExact_complete wire framed
  have projected : MixedBlockProjection.Source sha blake cursor projection :=
    MixedBlockProjection.planExact_project_source sha blake planned
  have lengthEq : projection.authorizationLeaves.length = plan.view.transactions.length :=
    projected.authorizationLeaves_length
  have hasLeaves : projection.authorizationLeaves ≠ [] := by
    intro empty
    rw [empty, List.length_nil] at lengthEq
    omega
  obtain ⟨root, reduced, _⟩ := Zcash.Commitments.AuthorizationMerkle.reduce_complete blake
    projection.authorizationLeaves maxPaddedLeaves hasLeaves (paddedLength_le _ (lengthEq.symm ▸ bounded))
  have checked : checkCount plan.view.transactions.length = .ok () := by
    have notEmpty : plan.view.transactions.length ≠ 0 := by omega
    simp [checkCount, notEmpty, Nat.not_lt_of_ge bounded]
  let result : Result := ⟨projection, Zcash.Commitments.TransactionMerkle.reduce sha projection.transactionLeaves, root⟩
  have reduced' : Zcash.Commitments.AuthorizationMerkle.reduce blake
      (plan.project sha blake).authorizationLeaves maxPaddedLeaves = .ok root := by
    simpa [projection] using reduced
  have decoded : decodeExact sha blake cursor = .ok result := by
    simp [decodeExact, planned, checked, fromProjection, reduced', Except.mapError,
      Except.bind, projection, result]
  exact ⟨result, decoded, decodeExact_sound sha blake decoded⟩

/-- Full equality is the only native agreement boundary. This does not assert
that a foreign parser will agree or make its result an authority. -/
theorem compareProjection_iff (derived kept : Result) (observed : Zcash.Primitives.Historical.Block) :
    compareProjection derived observed = some kept ↔ derived.projection.block = observed ∧ derived = kept := by
  by_cases same : derived.projection.block = observed <;> simp [compareProjection, same]

/-- The existing complete projection with the mixed route's explicit original
fingerprint and header interpretations. -/
def preV5Callbacks (sha : Interpretation) : SupportedIdentity.Callbacks where
  rawSha256 bytes := MixedBlockProjection.fingerprintValue (sha bytes)
  headerId := MixedBlockProjection.headerIdentity sha

private theorem preV5_fields (sha : Interpretation) (blake : Zcash.Primitives.Blake2b256.Interpretation)
    {index : Nat} {plans : List PlannedTransaction} {transactions : List Transaction}
    (source : TransactionSource sha blake index plans transactions)
    (domain : Zcash.Block.Supported.Identity.IdentityDomain (plans.map PlannedTransaction.view)) :
    SupportedBlockProjection.ProjectedTransactions (SupportedIdentity.projectionDigests sha (preV5Callbacks sha))
      (plans.map PlannedTransaction.view) transactions := by
  induction source with
  | nil => exact .nil
  | @preV5 index view guard bound transaction plans transactions _ value _ ih =>
      exact .cons ⟨guard, bound, value⟩ (ih domain.2)
  | v5 _ _ _ _ _ => exact False.elim domain.1
  | v6 _ _ _ => exact False.elim domain.1

/-- On the explicit old representation domain the old exact entrypoint
returns the same DTO, IDs, root, tail event, header comparison and duplicate-ID
observation. This asserts neither a modern mutation bit nor foreign parse fidelity. -/
theorem preV5_preserves (sha : Interpretation) (blake : Zcash.Primitives.Blake2b256.Interpretation)
    {cursor : Cursor} {result : Result} (source : Source sha blake cursor result)
    (domain : Zcash.Block.Supported.Identity.IdentityDomain result.projection.view.transactions) :
    SupportedIdentity.decodeExact sha (preV5Callbacks sha) cursor = .ok
      (Zcash.Block.Supported.Identity.summarize result.projection.view.header.merkleRoot
        result.projection.transactionLeaves result.transactionTree, result.projection.block, result.projection.view) := by
  obtain ⟨plan, txs, wire, framed, roles, assembled⟩ := source.projection
  have viewEq : result.projection.view = plan.view := congrArg Projection.view assembled
  have txEq : result.projection.block.transactions = txs := congrArg (·.block.transactions) assembled
  have fields := preV5_fields sha blake roles (by rwa [framed, ← viewEq])
  rw [framed] at fields
  have projected : SupportedBlockProjection.SourceSupportedBlockFields
      (SupportedIdentity.projectionDigests sha (preV5Callbacks sha)) cursor
      result.projection.block result.projection.view := by
    rw [viewEq]
    refine ⟨wire, ?_, ?_⟩
    · rw [txEq]
      exact fields.withBlockSource wire
    · rw [txEq]
      exact congrArg Projection.block assembled
  apply (SupportedIdentity.decodeExact_iff _ _ _ _ _ _).mpr
  refine ⟨?_, projected⟩
  rw [← source.transactionTree.reduce_eq]
  exact SupportedIdentity.source_identity_result projected domain

/-- Fixed transaction leaves determine the root and the named legacy tail
observation, independently of authorization. -/
theorem transactionTree_eq_of_transactionLeaves {sha : Interpretation}
    {blake : Zcash.Primitives.Blake2b256.Interpretation} {lc rc : Cursor} {left right : Result}
    (leftSource : Source sha blake lc left) (rightSource : Source sha blake rc right)
    (same : left.projection.transactionLeaves = right.projection.transactionLeaves) :
    left.transactionTree = right.transactionTree := by
  rw [← leftSource.transactionTree.reduce_eq, ← rightSource.transactionTree.reduce_eq, same]

/-- Whole-block locality respects both independent tree relations. Equality of
returned digests does not identify the two backing views. -/
theorem Source.backing_locality {sha : Interpretation}
    {blake : Zcash.Primitives.Blake2b256.Interpretation} {cursor replacement : Cursor}
    {result : Result} (source : Source sha blake cursor result)
    (frame : cursor.Replacement { cursor with position := cursor.limit } replacement) :
    ∃ relocated : Result,
      Source sha blake { replacement with limit := cursor.limit } relocated ∧
      relocated.projection.view = Zcash.Block.Supported.View.replaceSource result.projection.view
        { replacement with limit := cursor.limit } ∧
      relocated.projection.block = result.projection.block ∧
      relocated.projection.transactionLeaves = result.projection.transactionLeaves ∧
      relocated.projection.authorizationLeaves = result.projection.authorizationLeaves ∧
      relocated.transactionTree = result.transactionTree ∧
      relocated.authorizationRoot = result.authorizationRoot := by
  obtain ⟨projection, decoded, view, block, txids, authorizations⟩ := source.projection.backing_locality frame
  refine ⟨⟨projection, result.transactionTree, result.authorizationRoot⟩, ?_, view, block,
    txids, authorizations, rfl, rfl⟩
  refine ⟨MixedBlockProjection.decodeExact_sound sha blake decoded, ?_, ?_⟩
  · simpa only [txids] using source.transactionTree
  · simpa only [authorizations] using source.authorizationTree

private theorem decodeExact_after_projection {sha : Interpretation}
    {blake : Zcash.Primitives.Blake2b256.Interpretation} {cursor : Cursor} {projection : Projection}
    (decoded : MixedBlockProjection.decodeExact sha blake cursor = .ok projection) :
    decodeExact sha blake cursor =
      (checkCount projection.view.transactions.length >>= fun _ => fromProjection sha blake projection) := by
  cases planned : MixedBlockProjection.planExact cursor with
  | error error => simp [MixedBlockProjection.decodeExact, planned, Except.map] at decoded
  | ok plan =>
      have same : plan.project sha blake = projection :=
        Except.ok.inj (by simpa only [MixedBlockProjection.decodeExact, planned, Except.map] using decoded)
      subst projection
      rw [decodeExact, planned] <;> rfl

/-- The actual bounded constructor can decode the replacement without changing
any result other than the location of the retained source view. -/
theorem decodeExact_backing_locality {sha : Interpretation}
    {blake : Zcash.Primitives.Blake2b256.Interpretation} {cursor replacement : Cursor}
    {result : Result} (accepted : decodeExact sha blake cursor = .ok result)
    (frame : cursor.Replacement { cursor with position := cursor.limit } replacement) :
    ∃ relocated : Result,
      decodeExact sha blake { replacement with limit := cursor.limit } = .ok relocated ∧
      relocated.projection.view = Zcash.Block.Supported.View.replaceSource result.projection.view
        { replacement with limit := cursor.limit } ∧
      relocated.projection.block = result.projection.block ∧
      relocated.transactionTree = result.transactionTree ∧
      relocated.authorizationRoot = result.authorizationRoot := by
  have source := (decodeExact_sound sha blake accepted).projection
  obtain ⟨projection, decoded, view, block, txids, authorizations⟩ := source.backing_locality frame
  have newSource := MixedBlockProjection.decodeExact_sound sha blake decoded
  have count : projection.view.transactions.length = result.projection.view.transactions.length :=
    newSource.occurrence_lengths.trans
      ((congrArg (fun value : Zcash.Primitives.Historical.Block => value.transactions.length) block).trans
        source.occurrence_lengths.symm)
  let relocate (prior : Result) : Result := { prior with projection }
  have moved : decodeExact sha blake { replacement with limit := cursor.limit } =
      (decodeExact sha blake cursor).map relocate := by
    rw [decodeExact_after_projection decoded,
      decodeExact_after_projection (MixedBlockProjection.decodeExact_of_source sha blake source), count]
    simp only [fromProjection, txids, authorizations]
    cases checkCount result.projection.view.transactions.length with
    | error error => rfl
    | ok _ =>
      cases Zcash.Commitments.AuthorizationMerkle.reduce blake result.projection.authorizationLeaves
        maxPaddedLeaves <;> rfl
  rw [accepted] at moved
  exact ⟨relocate result, moved, view, block, rfl, rfl⟩

private theorem AuthorizationOnly.ids {sha : Interpretation} {blake : Zcash.Primitives.Blake2b256.Interpretation}
    {left right : List PlannedTransaction} (edits : AuthorizationOnly left right)
    {index : Nat} {leftTransactions rightTransactions : List Transaction}
    (leftSource : TransactionSource sha blake index left leftTransactions)
    (rightSource : TransactionSource sha blake index right rightTransactions) :
    leftTransactions.map (·.hash) = rightTransactions.map (·.hash) := by
  induction edits generalizing index leftTransactions rightTransactions with
  | nil => cases leftSource; cases rightSource; rfl
  | preV5 same _ ih =>
      cases leftSource with
      | preV5 lId _ lRest =>
        cases rightSource with
        | preV5 rId _ rRest =>
          simp only [List.map_cons]
          congr 1
          · have leftId := (Zcash.Transaction.Identity.PreV5.identify_iff sha _ _).mpr lId
            have rightId := (Zcash.Transaction.Identity.PreV5.identify_iff sha _ _).mpr rId
            exact leftId.symm.trans (congrArg (Zcash.Transaction.Identity.PreV5.identify sha) same |>.trans rightId)
          · exact ih lRest rRest
  | v5 lWire rWire same _ ih =>
      cases leftSource with
      | v5 lId _ lFields lRest =>
        cases rightSource with
        | v5 rId _ rFields rRest =>
          simp only [List.map_cons]
          congr 1
          · have id := lId.canonical.trans ((Zcash.Transaction.Identity.V5.digest_eq_of_effectPayload blake lWire rWire same).trans rId.canonical.symm)
            rw [lFields, rFields]
            exact congrArg (fun id : Zcash.Transaction.Identity.V5.TxId => V5ComputedProjection.digestHash32 id.raw) id
          · exact ih lRest rRest
  | v6 lWire rWire same _ ih =>
      cases leftSource with
      | v6 lRecord lRest =>
        cases rightSource with
        | v6 rRecord rRest =>
          simp only [List.map_cons]
          congr 1
          · obtain ⟨lId, lIdSource, lHash⟩ := lRecord.identity
            obtain ⟨rId, rIdSource, rHash⟩ := rRecord.identity
            have id := lIdSource.canonical.trans
              ((Zcash.Transaction.Digest.V6.Fields.txid_eq_of_effectPayload
                blake lWire rWire same).trans rIdSource.canonical.symm)
            rw [lHash, rHash]
            exact congrArg (fun id : Zcash.Transaction.Identity.V6.TxId =>
              V6ComputedProjection.hash32 id.raw) id
          · exact ih lRest rRest

/-- Authorization-only edits can change the raw fingerprint, authorization
root and admission. Only the ordered V1–V6 TxIDs and resulting transaction
tree are invariant. -/
theorem source_transactionTree_eq_of_authorizationOnly {sha : Interpretation}
    {blake : Zcash.Primitives.Blake2b256.Interpretation} {lc rc : Cursor} {left right : Result}
    (leftSource : Source sha blake lc left) (rightSource : Source sha blake rc right)
    (edits : AuthorizationOnlySource lc rc) :
    left.projection.transactionLeaves = right.projection.transactionLeaves ∧
      left.transactionTree = right.transactionTree := by
  obtain ⟨l, r, lWire, lFramed, rWire, rFramed, edit⟩ := edits
  obtain ⟨lp, lTxs, lw, lf, lt, leftBound⟩ := leftSource.projection
  obtain ⟨rp, rTxs, rWire', rf, rt, rightBound⟩ := rightSource.projection
  have leftEq : l = lp := Except.ok.inj ((MixedBlockProjection.planExact_complete lWire lFramed).symm.trans
    (MixedBlockProjection.planExact_complete lw lf))
  have rightEq : r = rp := Except.ok.inj ((MixedBlockProjection.planExact_complete rWire rFramed).symm.trans
    (MixedBlockProjection.planExact_complete rWire' rf))
  subst lp
  subst rp
  have leftTx : left.projection.block.transactions = lTxs := congrArg (·.block.transactions) leftBound
  have rightTx : right.projection.block.transactions = rTxs := congrArg (·.block.transactions) rightBound
  have same : left.projection.transactionLeaves = right.projection.transactionLeaves := by
    simpa [Projection.transactionLeaves, leftTx, rightTx] using edit.ids lt rt
  exact ⟨same, transactionTree_eq_of_transactionLeaves leftSource rightSource same⟩

end Zcash.Validation.Historical.MixedBlockCommitments
