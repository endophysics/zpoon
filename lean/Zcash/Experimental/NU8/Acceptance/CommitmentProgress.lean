module

public import Zcash.Experimental.NU8.Policy.Exec
public import Zcash.Experimental.NU8.Block.Proofs
public import Zcash.Commitments.AuthorizationMerkle.Proofs
public import Zcash.Commitments.TransactionMerkle.Proofs
public import Zcash.Experimental.NU8.Acceptance.CommitmentDigestProgress
public import Zcash.Experimental.NU8.Block.IdealTrees

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance

open Zcash.Primitives Zcash.Commitments Zcash.Validation.Historical

private theorem authorization_tree_eq {hash nodes root}
    (h : AuthorizationMerkle.Tree hash nodes root) :
    AuthorizationMerkle.reduceNodes hash nodes = root := by
  induction h with
  | singleton => rw [AuthorizationMerkle.reduceNodes.eq_def]
  | @step nodes parents root size round tree ih =>
    rw [AuthorizationMerkle.reduceNodes.eq_def]
    cases nodes with
    | nil => simp at size
    | cons left tail =>
      cases tail with
      | nil => simp at size
      | cons right tail =>
        rw [round.eq_round] at ih
        exact ih

private theorem authorization_spec_eq {hash leaves root}
    (h : AuthorizationMerkle.TreeSpec hash leaves root) :
    AuthorizationMerkle.reduceNodes hash (AuthorizationMerkle.paddedLeaves leaves) = root := by
  obtain ⟨padded, padding, tree⟩ := h
  rw [← padding.form]
  exact authorization_tree_eq tree

/-- The original transaction occurrence represented by one prepared item. -/
def itemTransaction : Block.Item → Block.Wire.Tx
  | .old plan => .old plan.view
  | .v7 original _ _ => .v7 original

/-- A V7 digest plan refers to the joined reading of the same original
occurrence and is the roots-only plan for that reading. -/
def ItemSource : Block.Item → Prop
  | .old _ => True
  | .v7 original joined roots =>
      joined.envelope = { original with cursor := (Block.Wire.Tx.v7 original).source } ∧
      roots = Zcash.Transaction.Digest.V7.Build.plan
        (Zcash.Transaction.Digest.V7.fields joined) none

/-- Per-occurrence message limits, independent of primitive replies. -/
def ItemFits (budget : Nat) : Block.Item → Prop
  | .old (.preV5 v _ _) =>
      (Zcash.Transaction.Identity.PreV5.originalBytes
        (SupportedBlockProjection.restrictedCursor v)).size ≤ Sha256.Batch.maxInputBytes
  | .old (.v5 v _) =>
      Zcash.Transaction.Digest.V5.Staged.WithinLimit (Zcash.Transaction.Identity.V5.tree v) ∧
      Zcash.Transaction.Digest.V5.Staged.WithinLimit
        (Zcash.Transaction.AuthorizationCommitment.V5.tree v)
  | .old (.v6 v _) =>
      Zcash.Transaction.Digest.V5.Staged.WithinLimit (Zcash.Transaction.Identity.V6.tree v) ∧
      Zcash.Transaction.Digest.V5.Staged.WithinLimit
        (Zcash.Transaction.AuthorizationCommitment.V6.tree v)
  | .v7 _ _ roots => Zcash.Transaction.Digest.V7.Fits roots budget ∧ roots.signing = none

/-- Independent block output projection and resource requirements. The rows
are the pure occurrence-indexed digest projections; the two tree requirements
refer to the complete ordered inventory, not to provider replies. -/
structure Constructible (sha : Sha256.Interpretation) (q : Block.Input)
    (p : Block.Plan) (b : Block.Result) : Prop where
  view : b.view = p.view
  inventory : p.items.map itemTransaction = p.view.transactions
  count : p.items.length ≤ q.countBudget
  rows : b.rows = p.items.zipIdx.map (Block.project sha Blake2b256.Model.hash q.job)
  fingerprint : b.fingerprint = MixedBlockProjection.fingerprintValue
    (sha (BlockProjection.originalBlockBytes p.view))
  header : b.headerId = MixedBlockProjection.headerIdentity sha
    (BlockProjection.originalHeaderBytes p.view.header)
  blockBytes : (BlockProjection.originalBlockBytes p.view).size ≤ Sha256.Batch.maxInputBytes
  headerBytes : (BlockProjection.originalHeaderBytes p.view.header).size ≤ Sha256.Batch.maxInputBytes
  itemsSource : ∀ item ∈ p.items, ItemSource item
  itemsFit : ∀ item ∈ p.items, ItemFits q.budget item
  transactionTree : TransactionMerkle.TreeSpec sha (b.rows.map Block.Row.txid) b.transactionTree
  authorizationTree : AuthorizationMerkle.TreeSpec Blake2b256.Model.hash
    (b.rows.map Block.Row.authorization) b.authorizationRoot
  nonempty : b.rows ≠ []
  padded : AuthorizationMerkle.paddedLength (b.rows.map Block.Row.authorization) ≤
    MixedBlockCommitments.maxPaddedLeaves

theorem pureBuilder_complete {sha q p b} (h : Constructible sha q p b) :
    Policy.pureBuilder sha q p = .ok b := by
  have tree := h.transactionTree.reduce_eq
  have authRoot := authorization_spec_eq h.authorizationTree
  have nonempty : b.rows.map Block.Row.authorization ≠ [] := by simpa using h.nonempty
  have auth : AuthorizationMerkle.reduce Blake2b256.Model.hash
      (b.rows.map Block.Row.authorization) MixedBlockCommitments.maxPaddedLeaves =
      .ok b.authorizationRoot := by
    simp [AuthorizationMerkle.reduce, nonempty, h.padded, authRoot]
  simp only [Policy.pureBuilder, Block.construct, ← h.rows, auth,
    Except.mapError, bind, Except.bind, pure, Except.pure]
  cases b
  simp_all
  exact ⟨h.view.symm, h.fingerprint.symm, h.header.symm⟩

private theorem row_complete (sha : Sha256.Interpretation) (job budget : Nat)
    (item : Block.Item) (i : Nat) (fits : ItemFits budget item) :
    Block.Staged.projectRow (Block.Staged.shaChannel job (Sha256.Batch.ideal sha))
      (Block.Staged.blakeChannel job Block.Staged.localBlake) job budget (item, i) =
      .ok (Block.project sha Blake2b256.Model.hash job (item, i)) := by
  open Zcash.Transaction in
  cases item with
  | old plan =>
    cases plan with
    | preV5 v domain bounded =>
      have digest := CommitmentDigestProgress.sha_double sha job .transactions i
        (Identity.PreV5.originalBytes (SupportedBlockProjection.restrictedCursor v)) fits
      simp only [Block.Staged.projectRow, digest, Except.mapError, bind, Except.bind,
        pure, Except.pure]
      simp only [Block.project]
      exact congrArg Except.ok (congrArg (fun t =>
        (⟨i, (Block.Wire.Tx.old v).source, .old t, AuthorizationMerkle.preV5Leaf⟩ : Block.Row))
        (MixedBlockCommitments.Staged.preV5_fields_staged sha v domain bounded))
    | v5 v admission =>
      obtain ⟨idFit, authFit⟩ := fits
      have id := CommitmentDigestProgress.v5_channel
        ⟨job,i,0,none,some 5⟩ (Identity.V5.tree v) idFit
      have auth := CommitmentDigestProgress.v5_channel
        ⟨job,i,0,none,some 5⟩ (AuthorizationCommitment.V5.tree v) authFit
      simp [Block.Staged.projectRow, Block.project, id, auth, Identity.V5.digest,
        AuthorizationCommitment.V5.digest, Except.mapError, bind, Except.bind, pure, Except.pure]
    | v6 v admission =>
      obtain ⟨idFit, authFit⟩ := fits
      have id := CommitmentDigestProgress.v5_channel
        (Digest.V6.Staged.scope job i 0 none) (Identity.V6.tree v) idFit
      have auth := CommitmentDigestProgress.v5_channel
        (Digest.V6.Staged.scope job i 0 none) (AuthorizationCommitment.V6.tree v) authFit
      simp only [Digest.V6.Staged.scope] at id auth
      simp [Block.Staged.projectRow, Block.project, Digest.V6.Staged.scope, id, auth, Identity.V6.digest,
        AuthorizationCommitment.V6.digest, Except.mapError, bind, Except.bind, pure, Except.pure]
  | v7 original joined roots =>
    obtain ⟨bound, onlyRoots⟩ := fits
    have progress := CommitmentDigestProgress.V7.channel ⟨job,i⟩ roots budget bound onlyRoots
    simp [Block.Staged.projectRow, Block.project, progress, Except.mapError,
      bind, Except.bind, pure, Except.pure]

private theorem rows_complete (sha : Sha256.Interpretation) (job budget : Nat)
    (items : List Block.Item) (fits : ∀ item ∈ items, ItemFits budget item) (offset : Nat) :
    (items.zipIdx offset).mapM
      (Block.Staged.projectRow (Block.Staged.shaChannel job (Sha256.Batch.ideal sha))
        (Block.Staged.blakeChannel job Block.Staged.localBlake) job budget) =
      .ok ((items.zipIdx offset).map (Block.project sha Blake2b256.Model.hash job)) := by
  induction items generalizing offset with
  | nil => rfl
  | cons item rest ih =>
    have first := row_complete sha job budget item offset (fits item (by simp))
    have following := ih (fun x mem => fits x (by simp [mem])) (offset + 1)
    simp [List.zipIdx, first, following, bind, Except.bind, pure, Except.pure]

theorem stagedBuilder_complete {sha q p b} (h : Constructible sha q p b) :
    Policy.stagedBuilder (Sha256.Batch.ideal sha) q p = .ok b := by
  have fp := CommitmentDigestProgress.sha_single sha q.job .blockFingerprint 0
    (BlockProjection.originalBlockBytes p.view) h.blockBytes
  have header := CommitmentDigestProgress.sha_double sha q.job .blockHeader 0
    (BlockProjection.originalHeaderBytes p.view.header) h.headerBytes
  have rows := rows_complete sha q.job q.budget p.items h.itemsFit 0
  have tree := Block.IdealTrees.transaction sha q.job (b.rows.map Block.Row.txid)
  have authTree := Block.IdealTrees.authorization q.job (b.rows.map Block.Row.authorization)
    MixedBlockCommitments.maxPaddedLeaves
  have authRoot := authorization_spec_eq h.authorizationTree
  have nonempty : b.rows.map Block.Row.authorization ≠ [] := by simpa using h.nonempty
  have auth : AuthorizationMerkle.reduce Blake2b256.Model.hash
      (b.rows.map Block.Row.authorization) MixedBlockCommitments.maxPaddedLeaves =
      .ok b.authorizationRoot := by
    simp [AuthorizationMerkle.reduce, nonempty, h.padded, authRoot]
  simp only [Policy.stagedBuilder, Block.Staged.build, fp, header, rows, ← h.rows,
    tree, authTree, auth, Except.mapError, bind, Except.bind, pure, Except.pure]
  cases b
  simp_all
  exact ⟨h.view.symm, h.fingerprint.symm, h.header.symm, h.transactionTree.reduce_eq⟩

theorem headerMatch_complete {ctx b checked}
    (h : Block.HeaderMatch Blake2b256.Model.hash ctx b checked) :
    Block.check Blake2b256.Model.hash ctx b = .ok checked := by
  have branches : b.view.transactions.all (Block.matchesEpoch ctx.epoch) = true :=
    List.all_eq_true.mpr h.branches
  have combined : HistoryAuthorization.combine Blake2b256.Model.hash ctx.history b.authorizationRoot =
      checked.combined := h.history.symm
  cases checked with
  | mk value =>
    simp [Block.check, Block.compareHeader, h.mode, h.parent, h.epoch, branches,
      h.merkle, combined, h.claimed]

end Zcash.Experimental.NU8.Acceptance
