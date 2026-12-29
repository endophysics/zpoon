module

public import Zcash.Chain.Historical.SaplingLifecycle.Accepted
public import Zcash.Chain.Historical.SaplingLifecycle.Opening
public import Zcash.Chain.Historical.SaplingLifecycle.V4Creator

@[expose] public section

namespace Zcash.Validation.Historical.UtxoProvenance

open Zcash.Types Zcash.Primitives Zcash.Primitives.Historical Zcash.Pools.Sapling.Statement
open Zcash.Encoding.Fields (Span)
open Zcash.Chain.Historical
open Zcash.Primitives.Pedersen.Protocol (tree)
open CheckedHistory (AcceptedOccurrence)
open SaplingTreeValidation (InitialRootAgreement)
open SaplingAuthorization
open ActionAuthorization (TxView)
open MixedBlockValidation (Accepted)

/-- Keep each format's original verification identity and receipt. There is
no common signing message, anchor, or synthesized transaction view. -/
inductive SaplingCreatorBatch where
  | v4 (source : SaplingV4.Occurrence) (receipt : Receipt) (plan : Plan)
  | modern (source : Occurrence) (receipt : Receipt) (plan : Plan)

def SaplingCreatorBatch.plan : SaplingCreatorBatch → Plan
  | .v4 _ _ p | .modern _ _ p => p

def SaplingCreatorBatch.format : SaplingCreatorBatch → Nat
  | .v4 .. => 4
  | .modern source _ _ => SaplingAuthorization.format source.transaction

def SaplingCreatorBatch.view : SaplingCreatorBatch → Zcash.Transaction.Supported.View
  | .v4 source _ _ => .v4 source.transaction
  | .modern source _ _ => source.transaction.supported

structure SaplingCreatorCall where
  parent : State
  time : Nat
  result : Accepted
  verification : SaplingCreatorBatch
  inputs : OutputInputs
  proof : Span

/-- The Output call at an index in a projected history. This certifies a
matching fixed execution; the projection alone does not identify a branch
edge. Use `RetainedSaplingCreator` when the actual edge is available. -/
structure SelectedSaplingCreator (sha : Sha256.Interpretation) (hash : Blake2b256.Interpretation)
    (blocks : List AcceptedOccurrence) (site : SaplingOutputCoordinate) (call : SaplingCreatorCall) : Prop where
  atBlock : blocks[site.blockIndex]? = some site.block
  history : FixedSaplingHistory sha hash tree (blocks.take site.blockIndex) call.parent
  observed : FixedSaplingStep sha hash tree call.parent site.block.raw call.time call.result
  owner : saplingRecord call.parent site.block.raw call.result = site.block
  selected : match call.verification with
    | .v4 source receipt plan =>
      ∃ row : Zcash.Pools.Sapling.WireV4.Output.View,
        ConcreteV4OutputAt sha hash call.parent site.block.raw call.time call.result site.ordinal site.index
          site.tx source.transaction site.cmu source receipt plan call.inputs row ∧ call.proof = row.proofSpan
    | .modern source receipt plan =>
      ConcreteOutputAt sha hash (blocks.take site.blockIndex) call.parent site.block.raw call.time call.result
        site.ordinal site.index site.tx source.transaction site.cmu source receipt plan call.inputs call.proof

theorem SelectedSaplingCreator.indexed {sha hash blocks site call}
    (selected : SelectedSaplingCreator sha hash blocks site call) :
    call.result.commitments.projection.view.transactions[site.ordinal]? = some call.verification.view := by
  have row := selected.selected
  cases h : call.verification with
  | v4 source receipt plan =>
    rw [h] at row
    obtain ⟨_, row, _⟩ := row
    simpa only [h, SaplingCreatorBatch.view, row.use.owner] using row.use.original.indexed
  | modern source receipt plan =>
    rw [h] at row
    simpa only [h, SaplingCreatorBatch.view, row.accounting.owner] using row.accounting.use.original.original

/-- Pin the creator's verification lane to the actual V4 transaction, not to
a different accepted transaction with an equal commitment or balance. -/
theorem SelectedSaplingCreator.v4 {sha hash blocks site call projection view}
    (selected : SelectedSaplingCreator sha hash blocks site call)
    (original : MixedBlockProjection.Source sha hash ⟨site.block.raw, 0, site.block.raw.size⟩ projection)
    (v4 : projection.view.transactions[site.ordinal]? = some (.v4 view)) :
    ∃ source receipt plan, call.verification = .v4 source receipt plan ∧ source.transaction = view := by
  have actual := saplingSourceView_unique original selected.observed.observation.source.1.1.commitments.projection ▸ v4
  have viewEq := Option.some.inj (selected.indexed.symm.trans actual)
  cases hv : call.verification with
  | v4 source receipt plan =>
    exact ⟨source, receipt, plan, rfl, by simpa [hv, SaplingCreatorBatch.view] using viewEq⟩
  | modern source receipt plan =>
    cases ht : source.transaction <;> simp [hv, SaplingCreatorBatch.view, ht, TxView.supported] at viewEq

/-- Only proof resources for creators, even when the spender uses a stronger
balance model elsewhere. Proofs for the two historical formats are indexed by
their actual and distinct transcripts. -/
structure SaplingCreatorModel where
  algorithms : Algorithms
  modernNative : Native
  modernProofs : Transcript → Option Witnesses
  v4 : SaplingV4.ProofModel

def _root_.Zcash.Validation.Historical.SaplingAuthorization.BalanceModel.creatorModel
    (model : BalanceModel) (v4 : SaplingV4.ProofModel) : SaplingCreatorModel :=
  ⟨model.algorithms, model.native, model.extraction.proofs, v4⟩

def SaplingCreatorModel.proofs (model : SaplingCreatorModel) : SaplingCreatorBatch → Option Witnesses
  | .v4 source receipt plan => model.v4.proofs ⟨source, receipt, plan⟩
  | .modern source receipt plan => model.modernProofs (transcript source receipt plan)

structure ModernSaplingCreatorEvents (model : SaplingCreatorModel) (source : Occurrence)
    (receipt : Receipt) (plan : Plan) : Prop where
  adapter : AdapterMeaning model.modernNative receipt
  sound : BatchSound model.modernNative model.algorithms source.job (plan.batch source)
  extraction : VerifiedProofs model.algorithms (transcript source receipt plan) →
    ∃ witnesses, model.modernProofs (transcript source receipt plan) = some witnesses ∧
      Ordered Coordinates.group Concrete.primitives plan witnesses

/-- Only the actual creator's acceptance and proof-extraction premises. -/
def SaplingCreatorEvents (model : SaplingCreatorModel) (call : SaplingCreatorCall) : Prop :=
  match call.verification with
  | .v4 source receipt plan => SaplingV4.ProofEvents model.v4 model.algorithms ⟨source, receipt, plan⟩
  | .modern source receipt plan => ModernSaplingCreatorEvents model source receipt plan

structure VerifiedSaplingCreator (sha : Sha256.Interpretation) (hash : Blake2b256.Interpretation)
    (blocks : List AcceptedOccurrence) (position : Nat) (leaf : BaseField) (site : SaplingOutputCoordinate)
    (call : SaplingCreatorCall) (model : SaplingCreatorModel) (assignment : Witnesses) (w : OutputWitness) : Prop where
  origin : SaplingOutputAt sha hash blocks position leaf site
  callAt : SelectedSaplingCreator sha hash blocks site call
  returned : model.proofs call.verification = some assignment
  ordered : Ordered Coordinates.group Concrete.primitives call.verification.plan assignment
  opening : SaplingOutputOpening model.algorithms.outputProof site.block.raw site.index leaf
    call.inputs call.proof assignment.outputs w

theorem VerifiedSaplingCreator.commitment {sha hash blocks position leaf site call model assignment w}
    (verified : VerifiedSaplingCreator sha hash blocks position leaf site call model assignment w) :
    call.inputs.cmu = leaf := verified.opening.commitment

theorem VerifiedSaplingCreator.meaning {sha hash blocks position leaf site call model assignment w}
    (verified : VerifiedSaplingCreator sha hash blocks position leaf site call model assignment w) :
    OutputMeaning Coordinates.group Concrete.primitives call.inputs w := verified.opening.meaning

variable {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation}
  {blocks : List AcceptedOccurrence} {before : State} {raw : ByteArray} {time : Nat} {result : Accepted}
  {ordinal index : Nat} {tx : Transaction} {transaction : TxView} {spend : Zcash.Pools.Sapling.Spend}
  {call : SaplingSpendCall} {model : BalanceModel} {assignment : Witnesses} {w : SpendWitness}

/-- Select the original Output row of a specified checked execution. Its
parent, receipt time and accepted result are preserved in the selected call. -/
theorem SaplingOutputAt.selectCreatorAtStep {position leaf site}
    (origin : SaplingOutputAt sha hash blocks position leaf site)
    (prior : FixedSaplingHistory sha hash tree (blocks.take site.blockIndex) before)
    (observed : FixedSaplingStep sha hash tree before site.block.raw time result)
    (owner : saplingRecord before site.block.raw result = site.block)
    (initial : InitialRootAgreement tree before.profile) :
    ∃ call, call.parent = before ∧ call.time = time ∧ call.result = result ∧
      SelectedSaplingCreator sha hash blocks site call := by
  obtain ⟨projection, _, original, _, _, ⟨view, atView, atRow⟩, _, _⟩ := origin.original
  have indexed := saplingSourceView_unique original observed.observation.source.1.1.commitments.projection ▸ atView
  have atTx : result.commitments.projection.block.transactions[site.ordinal]? = some site.tx := by
    rw [show result.commitments.projection.block = site.block.block from congrArg AcceptedOccurrence.block owner]
    exact origin.atTx
  have modern (transaction : TxView)
      (indexed : result.commitments.projection.view.transactions[site.ordinal]? = some transaction.supported) :
      ∃ call, call.parent = before ∧ call.time = time ∧ call.result = result ∧
        SelectedSaplingCreator sha hash blocks site call := by
    obtain ⟨source, receipt, plan, inputs, proof, selected⟩ :=
      observed.concreteOutput prior initial atTx indexed origin.atOutput
    refine ⟨⟨before, time, result, .modern source receipt plan, inputs, proof⟩, rfl, rfl, rfl,
      origin.atBlock, prior, observed, owner, ?_⟩
    change ConcreteOutputAt sha hash (blocks.take site.blockIndex) before site.block.raw time result site.ordinal site.index
      site.tx source.transaction site.cmu source receipt plan inputs proof
    rw [selected.accounting.same]
    exact selected
  cases view with
  | legacy => simp [SaplingTreeOccurrences.outputs] at atRow
  | v3 => simp [SaplingTreeOccurrences.outputs] at atRow
  | v4 =>
    obtain ⟨source, receipt, plan, inputs, row, selected⟩ :=
      observed.concreteV4Output prior atTx indexed origin.atOutput
    exact ⟨⟨before, time, result, .v4 source receipt plan, inputs, row.proofSpan⟩, rfl, rfl, rfl,
      origin.atBlock, prior, observed, owner, ⟨row, selected.use.transaction.symm ▸ selected, rfl⟩⟩
  | v5 view => exact modern (.v5 view) indexed
  | v6 view => exact modern (.v6 view) indexed

/-- Select an execution in the scope of a projected historical witness.
For a retained path, select against its full chronological edges instead. -/
theorem SaplingOutputAt.selectCreator {position leaf site}
    (origin : SaplingOutputAt sha hash blocks position leaf site)
    (history : FixedSaplingHistory sha hash tree blocks before) (initial : InitialRootAgreement tree before.profile) :
    ∃ call, SelectedSaplingCreator sha hash blocks site call := by
  obtain ⟨_, _, _, prior, observed, owner, profile⟩ := history.outputOwner origin.atBlock
  obtain ⟨call, _, _, _, selected⟩ := origin.selectCreatorAtStep prior observed owner (profile ▸ initial)
  exact ⟨call, selected⟩

theorem SaplingOutputAt.verifyCreator {position leaf site creator} {model : SaplingCreatorModel}
    (origin : SaplingOutputAt sha hash blocks position leaf site)
    (chosen : SelectedSaplingCreator sha hash blocks site creator)
    (events : SaplingCreatorEvents model creator) :
    ∃ assignment w, VerifiedSaplingCreator sha hash blocks position leaf site creator model assignment w := by
  have commitment (h : decodeBase site.cmu = some creator.inputs.cmu) : creator.inputs.cmu = leaf := by
    rw [origin.encoded, decodeBase_encodeBase] at h
    exact (Option.some.inj h).symm
  have selected := chosen.selected
  cases hv : creator.verification with
  | v4 source receipt plan =>
    rw [SaplingCreatorEvents, hv] at events
    rw [hv] at selected
    obtain ⟨row, output, proofAt⟩ := selected
    obtain ⟨ws, returned, ordered, admitted, proof, w, atRow, relation⟩ := output.extract events
    exact ⟨ws, w, origin, chosen, by simpa only [hv, SaplingCreatorModel.proofs] using returned,
      by simpa only [hv, SaplingCreatorBatch.plan] using ordered,
      commitment output.commitment, admitted, proofAt.symm ▸ proof, atRow, relation⟩
  | modern source receipt plan =>
    rw [SaplingCreatorEvents, hv] at events
    rw [hv] at selected
    obtain ⟨ws, returned, ordered, admitted, proof, w, atRow, relation⟩ :=
      selected.proofOpening events.adapter events.sound events.extraction
    exact ⟨ws, w, origin, chosen, by simpa only [hv, SaplingCreatorModel.proofs] using returned,
      by simpa only [hv, SaplingCreatorBatch.plan] using ordered,
      commitment selected.commitment, admitted, proof, atRow, relation⟩

namespace AcceptedSaplingLifecycle

variable (accepted : AcceptedSaplingLifecycle sha hash blocks before raw time result ordinal index tx transaction
  spend call model assignment w)
include accepted

/-- From a byte origin, use its original Output proof and the extraction
function of the same model. Keep the two opening failure categories distinct. -/
theorem matchCreator {n cut site}
    (atCut : RetainedSaplingAnchor sha hash blocks before spend.anchor call.inputs.anchor n cut)
    (initial : InitialRootAgreement tree before.profile)
    (origin : SaplingOutputAt sha hash (blocks.take n) w.path.position.toNat w.oldCommitment.u site)
    {v4 : SaplingV4.ProofModel}
    (events : ∀ creator, SelectedSaplingCreator sha hash (blocks.take n) site creator →
      SaplingCreatorEvents (model.creatorModel v4) creator) :
    ∃ creator ws opening,
      VerifiedSaplingCreator sha hash (blocks.take n) w.path.position.toNat w.oldCommitment.u site creator
        (model.creatorModel v4) ws opening ∧
      (SaplingOpening.Agrees opening w ∨ SaplingOpening.ExtractionAmbiguity opening w ∨ SaplingOpening.BindingFailure opening w) := by
  obtain ⟨creator, selected⟩ := origin.selectCreator atCut.history (atCut.profile ▸ initial)
  obtain ⟨ws, opening, verified⟩ := origin.verifyCreator selected (events creator selected)
  have leaf : decodeBase site.cmu = some creator.inputs.cmu := by rw [origin.encoded, decodeBase_encodeBase, verified.commitment]
  exact ⟨creator, ws, opening, verified,
    SaplingOpening.openingOrFailure verified.meaning accepted.meaning leaf origin.encoded⟩

/-- Ordinary case at the chosen retained anchor. The exclusions speak about a
local primitive query, point extraction, and two openings, not the existence
or the format of a creator. -/
theorem consume {n cut}
    (atCut : RetainedSaplingAnchor sha hash blocks before spend.anchor call.inputs.anchor n cut)
    (initial : InitialRootAgreement tree before.profile) (positive : w.value ≠ 0)
    (noCollision : ¬ SaplingPathCollision (blocks.take n) w)
    {v4 : SaplingV4.ProofModel}
    (events : ∀ site creator, SaplingOutputAt sha hash (blocks.take n) w.path.position.toNat w.oldCommitment.u site →
      SelectedSaplingCreator sha hash (blocks.take n) site creator → SaplingCreatorEvents (model.creatorModel v4) creator)
    (unambiguous : ∀ site creator ws opening,
      VerifiedSaplingCreator sha hash (blocks.take n) w.path.position.toNat w.oldCommitment.u site creator
        (model.creatorModel v4) ws opening →
      ¬ SaplingOpening.ExtractionAmbiguity opening w)
    (binding : ∀ site creator ws opening,
      VerifiedSaplingCreator sha hash (blocks.take n) w.path.position.toNat w.oldCommitment.u site creator
        (model.creatorModel v4) ws opening →
      ¬ SaplingOpening.BindingFailure opening w) :
    ∃ site creator ws opening,
      VerifiedSaplingCreator sha hash (blocks.take n) w.path.position.toNat w.oldCommitment.u site creator
        (model.creatorModel v4) ws opening ∧
      SaplingOpening.Agrees opening w ∧
      before.sapling.nullifiers[spend.nullifier]? = none ∧ SaplingSpendAt sha hash tree blocks before raw result ordinal index tx spend ∧
      Concrete.SpendEquations call.inputs w ∧ spend.nullifier = (Concrete.derive w).nullifier ∧
      RedJubjub.SpendValid Coordinates.group model.red call.inputs.rk call.plan.message (call.signature.extract raw) ∧
      AccountedSaplingUse sha hash blocks before raw time result ordinal tx transaction call.source call.receipt call.plan ∧
      tx.saplingBalance = assignment.net ∧
      let txs := result.commitments.projection.block.transactions
      result.after.sapling.valueBalance = before.sapling.valueBalance -
        ((txs.take ordinal).map Transaction.saplingBalance).sum - assignment.net -
        ((txs.drop (ordinal + 1)).map Transaction.saplingBalance).sum := by
  obtain ⟨site, origin⟩ := (accepted.originOrCollision atCut positive).resolve_right noCollision
  obtain ⟨creator, ws, opening, verified, outcome⟩ :=
    accepted.matchCreator atCut initial origin (fun creator => events site creator origin)
  have agree := outcome.resolve_right fun failure => failure.elim (unambiguous _ _ _ _ verified) (binding _ _ _ _ verified)
  exact ⟨site, creator, ws, opening, verified, agree, accepted.freshParent, accepted.selected.state, accepted.equations,
    accepted.nullifier, accepted.signatureValid, accepted.selected.accounting, accepted.transactionAccounting.1,
    accepted.installedBalance⟩

end AcceptedSaplingLifecycle
end Zcash.Validation.Historical.UtxoProvenance
