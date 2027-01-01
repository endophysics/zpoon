module

public import Zcash.Chain.Historical.BranchSpec
public import Zcash.Validation.Historical.StateInvariantSpec
public import Zcash.Validation.Historical.MixedBlockValidationExec
public import Zcash.Primitives.Sha256.Exec
public import Zcash.Primitives.Blake2b256.Exec
import all Zcash.Validation.Historical.MixedBlockCommitmentsProofs
import all Zcash.Validation.Historical.NoteTreeValidationProofs
import all Zcash.Header.Historical.Proofs
import all Zcash.Header.Historical.ArithmeticProofs

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.LocalSource

open Zcash.Chain.Historical.Branch (Input Candidate)
open Zcash.Encoding.Fields (Cursor Steps)
open Zcash.Primitives
open Zcash.Upgrades.Historical
open Zcash.Validation.Historical
open Zcash.Validation.Historical.MixedBlockValidation (PreparedSource)

/-- The complete original candidate, including its original receipt time. -/
def cursor (input : Input) : Cursor := ⟨input.raw, 0, input.raw.size⟩

/-- An ordinary submission to the dedicated local route has no attached verdicts. -/
def candidate (input : Input) : Candidate := ⟨input, []⟩

open Zcash.Pools.Orchard.NoteTree in
/-- Canonical retained frontier bytes and the exact count they encode, plus
  the activation constraint for a pool the parent has not used yet. -/
def FrontierSource (parent : NotePoolState) : Prop :=
  (parent.active = false → parent.current = emptyOrchardState.current) ∧
  ∃ frontier : Frontier Node depth, Codec.Format parent.current.frontier frontier ∧
    frontier.count = parent.current.leafCount

/-- Hash-free admission of the selected parent's actual local caches. -/
structure ParentGeometry (parent : State) (policy : Policy) : Prop where
  orchard : policy.orchard = true → FrontierSource parent.orchard
  ironwood : policy.ironwood = true → FrontierSource parent.ironwood

/-- Independent facts covering the selected historical opening of the
  original bytes. No result of a decoder, preparation or worker is input. -/
structure Preparation (parent : State) (input : Input) (scope : MixedBlockValidation.Prepared) : Prop where
  original : PreparedSource Sha256.hash Blake2b256.hash parent (cursor input) input.receivedAt scope
  fold : SourcePreparedFold parent scope.commitments.projection.block scope.prepared
  vacant : SourceVacantTransactions parent.utxos scope.commitments.projection.block.transactions
  transactions : ∀ tx ∈ scope.commitments.projection.block.transactions,
    SourceTransaction parent.profile.consensus scope.prepared.era (parent.height + 1)
      scope.commitments.projection.block.time tx
  geometry : ParentGeometry parent scope.selected

open Zcash.Pools.Orchard.NoteTree in
private theorem FrontierSource.check {parent : NotePoolState} (source : FrontierSource parent) (pool) :
    ∃ frontier, NoteTreeValidation.checkParent pool parent = .ok frontier := by
  obtain ⟨inactive, frontier, format, count⟩ := source
  have honest : ¬ (parent.active = false ∧ parent.current ≠ emptyOrchardState.current) :=
    fun h => h.2 (inactive h.1)
  exact ⟨frontier, by simp [NoteTreeValidation.checkParent, honest, Codec.decode_iff.mpr format, count,
    bind, Except.bind, pure, Except.pure, Except.mapError]⟩

theorem ParentGeometry.check {parent selected} (source : ParentGeometry parent selected) :
    NoteTreeValidation.preflight parent selected.orchard selected.ironwood = .ok () := by
  cases o : selected.orchard <;> cases i : selected.ironwood
  · simp [NoteTreeValidation.preflight, pure, Except.pure]
  · obtain ⟨_, ironwood⟩ := (source.ironwood i).check .ironwood
    simp [NoteTreeValidation.preflight, ironwood, bind, Except.bind, pure, Except.pure]
  · obtain ⟨_, orchard⟩ := (source.orchard o).check .orchard
    simp [NoteTreeValidation.preflight, orchard, bind, Except.bind, pure, Except.pure]
  · obtain ⟨_, orchard⟩ := (source.orchard o).check .orchard
    obtain ⟨_, ironwood⟩ := (source.ironwood i).check .ironwood
    simp [NoteTreeValidation.preflight, orchard, ironwood, bind, Except.bind, pure, Except.pure]

private theorem occurrenceBytes {α : Type} {E : Cursor → α → Cursor → Prop} {width count start stop xs}
    (minWire : Zcash.Encoding.Fields.ElementMinimum width E) (rows : Steps E count start xs stop) :
    start.position + width * xs.length ≤ stop.position := by
  induction rows with
  | nil => simp
  | cons first _ ih =>
    have extent := (minWire first).2.2.2.1
    simp only [List.length_cons, Nat.mul_succ]
    omega

private theorem leafBound {input : Input} {view : Zcash.Block.Supported.View}
    (wire : Zcash.Block.Supported.ViewWireSpec (cursor input) view
      { cursor input with position := (cursor input).limit })
    (small : input.raw.size ≤ Zcash.Types.maxBlockBytes) :
    view.transactions.length ≤ MixedBlockCommitments.maxPaddedLeaves := by
  obtain ⟨_afterHeader, _, counted, _layout⟩ := wire.2.2.2
  obtain ⟨_, _, _, _, steps⟩ := counted
  have fit := occurrenceBytes Zcash.Transaction.Supported.elementMinimum steps
  change _ + 10 * view.transactions.length ≤ input.raw.size at fit
  change input.raw.size ≤ 2000000 at small
  change view.transactions.length ≤ 262144
  omega

private theorem authorizationRoot_eq {blake nodes root}
    (tree : Zcash.Commitments.AuthorizationMerkle.Tree blake nodes root) :
    Zcash.Commitments.AuthorizationMerkle.reduceNodes blake nodes = root := by
  induction tree with
  | singleton => rw [Zcash.Commitments.AuthorizationMerkle.reduceNodes.eq_def]
  | @step nodes parents root size round _ ih =>
    have same := round.eq_round
    subst parents
    cases nodes with
    | nil => simp at size
    | cons left rest =>
      cases rest with
      | nil => simp at size
      | cons right more =>
        rw [Zcash.Commitments.AuthorizationMerkle.reduceNodes.eq_def]
        exact ih

private theorem rawSize_eq {input : Input} {result : MixedBlockCommitments.Result}
    (source : MixedBlockCommitments.Source Sha256.hash Blake2b256.hash (cursor input) result) :
    result.projection.block.rawSize = input.raw.size := by
  obtain ⟨plan, _, wire, _, _, assembly⟩ := source.projection
  rw [assembly]
  have backing : plan.view.cursor.bytes = input.raw := congrArg Cursor.bytes wire.1
  have first : plan.view.span.start = 0 := wire.2.1
  have last : plan.view.span.stop = input.raw.size := wire.2.2.1
  simp [MixedBlockProjection.Plan.assemble, BlockProjection.fields, BlockProjection.originalBlockBytes,
    backing, first, last]

/-- The byte bound for the raw entry branch is the bound on the same
  source-projected candidate, not an unrelated input-size assertion. -/
theorem Preparation.rawSize {parent input scope} (source : Preparation parent input scope) :
    input.raw.size ≤ Zcash.Types.maxBlockBytes :=
  rawSize_eq source.original.commitments ▸ source.original.admission.shape.1

/-- Recover exactly the original mixed projection and both roots, not merely
  an existential successfully decoded DTO. The frame supplies the bound on
  count; the authorization tree itself fixes the returned root. -/
private theorem decode_of_source {input : Input} {result : MixedBlockCommitments.Result}
    (source : MixedBlockCommitments.Source Sha256.hash Blake2b256.hash (cursor input) result)
    (nonempty : result.projection.block.transactions ≠ [])
    (small : input.raw.size ≤ Zcash.Types.maxBlockBytes) :
    MixedBlockCommitments.decodeExact Sha256.hash Blake2b256.hash (cursor input) = .ok result := by
  obtain ⟨projection, transactionTree, authorizationRoot⟩ := result
  obtain ⟨projectionSource, transactionTreeSource, padded, paddedSource, treeSource⟩ := source
  have viewLength : projection.view.transactions.length = projection.block.transactions.length :=
    projectionSource.occurrence_lengths
  have authLength : projection.authorizationLeaves.length = projection.view.transactions.length :=
    projectionSource.authorizationLeaves_length
  obtain ⟨plan, transactions, wire, framed, projected, assembly⟩ := projectionSource
  change projection = _ at assembly
  have planEq : plan.project Sha256.hash Blake2b256.hash = projection := by
    rw [assembly, MixedBlockProjection.Plan.project, projected.projected]
  have viewEq : projection.view = plan.view := congrArg MixedBlockProjection.Projection.view planEq.symm
  rw [viewEq] at authLength viewLength
  have count : 0 < plan.view.transactions.length := viewLength.symm ▸ List.length_pos_iff.mpr nonempty
  have bound := leafBound wire small
  have notEmpty : projection.authorizationLeaves ≠ [] := paddedSource.nonempty
  have padding : Zcash.Commitments.AuthorizationMerkle.paddedLength projection.authorizationLeaves ≤
      MixedBlockCommitments.maxPaddedLeaves :=
    MixedBlockCommitments.paddedLength_le _ (authLength.symm ▸ bound)
  have reduced : Zcash.Commitments.AuthorizationMerkle.reduce Blake2b256.hash projection.authorizationLeaves
      MixedBlockCommitments.maxPaddedLeaves = .ok authorizationRoot := by
    simp [Zcash.Commitments.AuthorizationMerkle.reduce, notEmpty, padding,
      ← paddedSource.form, authorizationRoot_eq treeSource]
  simp [MixedBlockCommitments.decodeExact, MixedBlockProjection.planExact_complete wire framed,
    MixedBlockCommitments.checkCount, Nat.ne_of_gt count, Nat.not_lt_of_ge bound, planEq,
    MixedBlockCommitments.fromProjection, reduced, transactionTreeSource.reduce_eq,
    bind, Except.bind, pure, Except.pure, Except.mapError]

theorem Preparation.decode {parent input scope} (source : Preparation parent input scope) :
    MixedBlockCommitments.decodeExact Sha256.hash Blake2b256.hash (cursor input) = .ok scope.commitments :=
  decode_of_source source.original.commitments source.original.admission.shape.2.1 source.rawSize

open Zcash.Header.Historical in
/-- Discharge the exact header window, target representation and difficulty
  guards at the original receipt time. -/
theorem headerChecks_of_source {parent block time} (source : SourceHeaderContext parent block time) :
    headerChecks parent block time = .ok () := by
  obtain ⟨prev, version, median, medianSource, window, mtp, future, target, difficulty⟩ := source
  have medianEq : median = medianTimePast parent.headers :=
    sourceMedian_unique medianSource (medianTimePast_source parent.headers)
  subst median
  obtain ⟨target, decoded, reencoded⟩ := target
  have bits := expectedBitsAt_complete _ _ _ _ difficulty
  cases first : parent.profile.consensus.exceptions.mtpFutureFirstHeight <;>
    simp_all [headerChecks, require, bind, Except.bind, SourceLocalFuture,
      Zcash.Header.Compact.canonicalBits]

/-- A source-selected policy rules out the early experimental cutoff. -/
theorem Preparation.beforeCutoff {parent input scope} (source : Preparation parent input scope) :
    MixedBlockValidation.nu8Preflight parent = false := by
  have era := (eraAt_matches_source parent.profile.consensus (parent.height + 1)).trans
    source.original.admission.eraSelected
  have supported := source.original.admission.supportedNext.1
  have selected : selectAt parent.profile.consensus ⟨⟨parent.height⟩, parent.height + 1⟩ =
      .selected (policy parent.profile.consensus (parent.height + 1) scope.prepared.era) := by
    rw [selectAt_next, era]
    cases h : scope.prepared.era <;> simp_all
  cases h : MixedBlockValidation.nu8Preflight parent with
  | false => rfl
  | true => rw [MixedBlockValidation.nu8Preflight_selectAt parent h] at selected; cases selected

/-- The final mixed adapter is transparent once its ordinary fold and its
  original commitments have been derived. -/
theorem Preparation.assemble {parent input scope} (source : Preparation parent input scope)
    (ordinary : prepareBlock parent scope.commitments.projection.block input.receivedAt = .ok scope.prepared) :
    MixedBlockValidation.prepare Sha256.hash Blake2b256.hash parent (cursor input) input.receivedAt = .ok scope := by
  rcases scope with ⟨commitments, selected, prepared⟩
  have effective : prepared.effective = selected := source.original.effectivePolicy
  have sameEra : prepared.era = selected.era := congrArg Policy.era effective
  have decoded : MixedBlockCommitments.decodeExact Sha256.hash Blake2b256.hash (cursor input) = .ok commitments :=
    source.decode
  have tree : NoteTreeValidation.preflight parent selected.orchard selected.ironwood = .ok () :=
    source.geometry.check
  have next : MixedBlockValidation.selectNextPolicy parent = .ok selected := by
    simp [MixedBlockValidation.selectNextPolicy, source.original.selectedPolicy]
  have root : commitments.transactionTree.root = commitments.projection.block.merkleRoot :=
    source.original.transactionRoot
  simp [MixedBlockValidation.prepare, source.beforeCutoff, decoded, MixedBlockValidation.prepareFromResult,
    next, root, effective, sameEra, tree, ordinary, bind, Except.bind, pure, Except.pure, Except.mapError]

end Zcash.Runtime.Historical.BranchProbe.LocalSource
