module

public import Zcash.Runtime.Historical.LocalSourcePreparation
public import Zcash.Runtime.NU8HistoricalPrepareInputs
public import Zcash.Primitives.Blake2b256.Proofs
import all Zcash.Runtime.Historical.LocalSourcePreparation
import all Zcash.Validation.Historical.Proofs
import all Zcash.Validation.Historical.Exec

@[expose] public section

namespace Zcash.Runtime.NU8Capacity.SourceHistorical

open Zcash.Primitives Zcash.Primitives.Historical Zcash.Validation.Historical
open Zcash.Upgrades.Historical Zcash.Network.Historical
open Zcash.Runtime.Historical.BranchProbe.LocalSource
open HistoricalPrepare

private theorem FoldSteps.ofRun {s p t start txs finish}
    (ran : applyOrdinaries s p (s.height + 1) t start txs = .ok finish) :
    FoldSteps s p t start txs finish := by
  induction txs generalizing start with
  | nil => cases Except.ok.inj ran; exact .nil
  | cons tx rest ih =>
    simp only [applyOrdinaries, except_bind_success] at ran
    obtain ⟨mid, step, tail⟩ := ran
    exact .next step (ih tail)

private theorem mapSuccess (f : α → β) (x : Except ε α) (y : β) :
    f <$> x = .ok y ↔ ∃ z, x = .ok z ∧ f z = y := by
  cases x <;> simp [Functor.map, Except.map]

set_option maxHeartbeats 600000 in
/-- Read the old NU8 staged preparer's predicates back from the pure
preparation derived by the shared semantic fold. This is a private bridge,
not an application-side preparation-success premise. -/
private theorem blockInputs {s b t p q}
    (active : selectAt s.profile.consensus ⟨⟨s.height⟩,s.height + 1⟩ = .selected p)
    (policyEq : p = policy s.profile.consensus (s.height + 1) p.era)
    (ran : prepareBlock s b t = .ok q) : BlockInputs s b t p q := by
  cases txs : b.transactions with
  | nil => simp [prepareBlock, active, txs, require, bind, Except.bind] at ran
  | cons cb rest =>
    simp only [prepareBlock, active, txs, except_bind_success, except_mapError_success, exists_unit,
      require_success] at ran
    obtain ⟨shape, shielded, header, vacancy, context, cbShape, height, legacy, flags, notes, founders,
      orchard, orchardAdded, orchardAnchor, ironwood, ironwoodAdded, ironwoodAnchor,
      pool, folded, foldedRun, remaining⟩ := ran
    cases amount : coinbaseOutputValue s.profile.consensus cb with
    | none => simp [amount, bind, Except.bind] at remaining
    | some value =>
      simp only [amount, except_bind_success, Except.ok.injEq, exists_eq_left', exists_eq_left] at remaining
      cases payout : checkedCoinbaseClaimAndDelta p.rewards s.profile.consensus (s.height + 1)
        value folded.fees s.nsmValueBalance with
      | none => simp [payout, bind, Except.bind] at remaining
      | some reward =>
        simp only [payout, except_bind_success, mapSuccess, exists_unit, require_success,
          Except.ok.injEq, exists_eq_left', exists_eq_left, except_pure_success] at remaining
        obtain ⟨claim, o, i, eq⟩ := remaining
        subst q
        have geometry : b.rawSize ≤ Zcash.Types.maxBlockBytes ∧ b.transactions.length ≤ Zcash.Types.maxBlockBytes ∧
          noDuplicates (b.transactions.map Transaction.hash) = true := by
          simp only [List.isEmpty_cons, Bool.not_false, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at shape
          simpa only [txs] using And.intro shape.1.1 (And.intro shape.1.2 shape.2)
        have canonical := buildJobs_matches_canonical_plan s b p.era folded.contextsRev.reverse
        rw [← policyEq] at canonical
        simpa only [assembled, txs, canonical] using
          BlockInputs.valid txs geometry.1 geometry.2.1 geometry.2.2 (by simpa only [txs] using shielded)
          header (by simpa only [txs] using vacancy) context cbShape height legacy flags notes founders orchardAdded
          orchardAnchor ironwoodAdded ironwoodAnchor pool (FoldSteps.ofRun foldedRun) amount payout claim
          (by simpa [txs] using o) (by simpa [txs] using i)

private theorem choosePolicy {parent : State} {selected : Policy}
    (choose : selectPolicy parent.profile (MixedBlockValidation.candidate parent) = .selected selected) :
    selectAt parent.profile.consensus ⟨⟨parent.height⟩,parent.height+1⟩ = .selected selected := by
  by_cases valid : Zcash.Network.Historical.validDeployment parent.profile = true
  · simpa [selectPolicy,checkDeployment,valid,MixedBlockValidation.candidate] using choose
  · simp [selectPolicy,checkDeployment,valid] at choose

private theorem canonicalPolicy {parent : State} {selected : Policy}
    (active : selectAt parent.profile.consensus ⟨⟨parent.height⟩,parent.height+1⟩ = .selected selected) :
    selected = policy parent.profile.consensus (parent.height+1) selected.era := by
  rw [selectAt_next] at active
  split at active <;> try contradiction
  · rw [← PolicySelection.selected.inj active]; rfl
  all_goals split at active <;> contradiction

set_option maxHeartbeats 600000 in
private theorem framedSource {parent input scope} (source : Preparation parent input scope) :
    Framed Sha256.hash (cursor input) scope.commitments := by
  have blakeEq : Blake2b256.hash = Blake2b256.Model.hash := funext fun p => funext (Blake2b256.hash_eq_model p)
  have commitments := source.original.commitments
  rw [blakeEq] at commitments
  obtain ⟨project, merkle, padded, paddedSource, tree⟩ := commitments
  have lengths := project.occurrence_lengths
  obtain ⟨plan, _, wire, framed, projected, assembly⟩ := project
  have projection : scope.commitments.projection = plan.project Sha256.hash Blake2b256.Model.hash := by
    rw [assembly, MixedBlockProjection.Plan.project, projected.projected]
  have view : scope.commitments.projection.view = plan.view := congrArg MixedBlockProjection.Projection.view projection
  rw [view] at lengths
  exact ⟨plan, wire, framed, lengths.symm ▸ List.length_pos_iff.mpr source.original.admission.shape.2.1,
    leafBound wire source.rawSize, projection, merkle.reduce_eq.symm,
    ((congrArg (Zcash.Commitments.AuthorizationMerkle.reduceNodes Blake2b256.Model.hash)
      paddedSource.form.symm).trans (authorizationRoot_eq tree)).symm⟩

/-- The selected source's framing and fold produce the original NU8
preparation inputs. Both commitment trees are bound to their source trees. -/
theorem preparationInputs {parent input scope}
    (source : Preparation parent input scope)
    (ordinary : prepareBlock parent scope.commitments.projection.block input.receivedAt = .ok scope.prepared) :
    Inputs Sha256.hash parent (cursor input) input.receivedAt scope := by
  have choose := source.original.selectedPolicy
  have active := choosePolicy choose
  exact ⟨framedSource source, source.original.transactionRoot, choose, source.geometry.orchard,
    source.geometry.ironwood, blockInputs active (canonicalPolicy active) ordinary⟩

end Zcash.Runtime.NU8Capacity.SourceHistorical
