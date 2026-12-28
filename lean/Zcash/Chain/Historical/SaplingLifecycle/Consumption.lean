module

public import Zcash.Chain.Historical.SaplingLifecycle.Accepted
public import Zcash.Chain.Historical.SaplingLifecycle.Opening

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

/-- The extra statement lane applies only if the byte-origin transaction was
actually V5 or V6. This is format evidence about the same original buffer;
it supplies neither a commitment match nor a creator witness. -/
def ModernSaplingCreator (sha : Sha256.Interpretation) (hash : Blake2b256.Interpretation)
    (site : SaplingOutputCoordinate) : Prop :=
  ∃ (projection : MixedBlockProjection.Projection) (transaction : TxView),
    MixedBlockProjection.Source sha hash ⟨site.block.raw, 0, site.block.raw.size⟩ projection ∧
      projection.view.transactions[site.ordinal]? = some transaction.supported

structure SaplingCreatorCall where
  parent : State
  time : Nat
  result : Accepted
  transaction : TxView
  source : Occurrence
  receipt : Receipt
  plan : Plan
  inputs : OutputInputs
  proof : Span

/-- The selected creator call is a row of the block at this exact history
index, with its own parent history and verification transcript. -/
structure SelectedSaplingCreator (sha : Sha256.Interpretation) (hash : Blake2b256.Interpretation)
    (blocks : List AcceptedOccurrence) (site : SaplingOutputCoordinate) (call : SaplingCreatorCall) : Prop where
  atBlock : blocks[site.blockIndex]? = some site.block
  history : FixedSaplingHistory sha hash tree (blocks.take site.blockIndex) call.parent
  observed : FixedSaplingStep sha hash tree call.parent site.block.raw call.time call.result
  owner : saplingRecord call.parent site.block.raw call.result = site.block
  selected : ConcreteOutputAt sha hash (blocks.take site.blockIndex) call.parent site.block.raw call.time call.result
    site.ordinal site.index site.tx call.transaction site.cmu call.source call.receipt call.plan call.inputs call.proof

/-- Only the actual creator's acceptance premises. Creator extraction does
not require opening a binding signature or proving a creator balance. -/
structure SaplingCreatorEvents (model : BalanceModel) (call : SaplingCreatorCall) : Prop where
  adapter : AdapterMeaning model.native call.receipt
  sound : BatchSound model.native model.algorithms call.source.job (call.plan.batch call.source)
  extraction : OrderedProofExtraction Coordinates.group Concrete.primitives model.algorithms model.extraction
    (transcript call.source call.receipt call.plan)

structure VerifiedSaplingCreator (sha : Sha256.Interpretation) (hash : Blake2b256.Interpretation)
    (blocks : List AcceptedOccurrence) (position : Nat) (leaf : BaseField) (site : SaplingOutputCoordinate)
    (call : SaplingCreatorCall) (model : BalanceModel) (assignment : Witnesses) (w : OutputWitness) : Prop where
  origin : SaplingOutputAt sha hash blocks position leaf site
  callAt : SelectedSaplingCreator sha hash blocks site call
  returned : model.extraction.proofs (transcript call.source call.receipt call.plan) = some assignment
  admitted : call.inputs.Admitted Coordinates.group
  verifiedProof : model.algorithms.outputProof outputKey call.inputs.instanceValues (call.proof.extract site.block.raw)
  atWitness : assignment.outputs[site.index]? = some w
  meaning : OutputMeaning Coordinates.group Concrete.primitives call.inputs w

variable {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation}
  {blocks : List AcceptedOccurrence} {before : State} {raw : ByteArray} {time : Nat} {result : Accepted}
  {ordinal index : Nat} {tx : Transaction} {transaction : TxView} {spend : Zcash.Pools.Sapling.Spend}
  {call : SaplingSpendCall} {model : BalanceModel} {assignment : Witnesses} {w : SpendWitness}

theorem SaplingOutputAt.selectCreator {position leaf site}
    (origin : SaplingOutputAt sha hash blocks position leaf site)
    (history : FixedSaplingHistory sha hash tree blocks before) (initial : InitialRootAgreement tree before.profile)
    (modern : ModernSaplingCreator sha hash site) : ∃ call, SelectedSaplingCreator sha hash blocks site call := by
  obtain ⟨_, view, original, indexed⟩ := modern
  obtain ⟨parent, time, result, source, receipt, plan, inputs, proof, history, observed, owner, selected⟩ :=
    history.concreteOutputAt initial origin.atBlock original origin.atTx indexed origin.atOutput
  exact ⟨⟨parent, time, result, view, source, receipt, plan, inputs, proof⟩, origin.atBlock,
    history, observed, owner, selected⟩

theorem SaplingOutputAt.verifyCreator {position leaf site creator}
    (origin : SaplingOutputAt sha hash blocks position leaf site)
    (chosen : SelectedSaplingCreator sha hash blocks site creator)
    (meaning : VerifierMeaning Coordinates.group model.algorithms Concrete.primitives model.red)
    (events : SaplingCreatorEvents model creator) :
    ∃ assignment w, VerifiedSaplingCreator sha hash blocks position leaf site creator model assignment w := by
  obtain ⟨ws, returned, _, admitted, proof, w, atRow, relation⟩ :=
    chosen.selected.extract events.adapter events.sound meaning events.extraction
  exact ⟨ws, w, origin, chosen, returned, admitted, proof, atRow, relation⟩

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
    (modern : ModernSaplingCreator sha hash site)
    (meaning : VerifierMeaning Coordinates.group model.algorithms Concrete.primitives model.red)
    (events : ∀ creator, SelectedSaplingCreator sha hash (blocks.take n) site creator → SaplingCreatorEvents model creator) :
    ∃ creator ws opening,
      VerifiedSaplingCreator sha hash (blocks.take n) w.path.position.toNat w.oldCommitment.u site creator model ws opening ∧
      (SaplingOpening.Agrees opening w ∨ SaplingOpening.ExtractionAmbiguity opening w ∨ SaplingOpening.BindingFailure opening w) := by
  obtain ⟨creator, selected⟩ := origin.selectCreator atCut.history (atCut.profile ▸ initial) modern
  obtain ⟨ws, opening, verified⟩ := origin.verifyCreator selected meaning (events creator selected)
  exact ⟨creator, ws, opening, verified,
    SaplingOpening.openingOrFailure verified.meaning accepted.meaning selected.selected.commitment origin.encoded⟩

/-- Ordinary case at the chosen retained anchor. The exclusions speak about a
local primitive query, point extraction, and two openings, not the existence
of a creator. The separately named format premise keeps V4 byte origin usable
without asserting a V4 verifier. -/
theorem consume {n cut}
    (atCut : RetainedSaplingAnchor sha hash blocks before spend.anchor call.inputs.anchor n cut)
    (initial : InitialRootAgreement tree before.profile) (positive : w.value ≠ 0)
    (noCollision : ¬ SaplingPathCollision (blocks.take n) w)
    (modern : ∀ site, SaplingOutputAt sha hash (blocks.take n) w.path.position.toNat w.oldCommitment.u site →
      ModernSaplingCreator sha hash site)
    (meaning : VerifierMeaning Coordinates.group model.algorithms Concrete.primitives model.red)
    (events : ∀ site creator, SaplingOutputAt sha hash (blocks.take n) w.path.position.toNat w.oldCommitment.u site →
      SelectedSaplingCreator sha hash (blocks.take n) site creator → SaplingCreatorEvents model creator)
    (unambiguous : ∀ site creator ws opening,
      VerifiedSaplingCreator sha hash (blocks.take n) w.path.position.toNat w.oldCommitment.u site creator model ws opening →
      ¬ SaplingOpening.ExtractionAmbiguity opening w)
    (binding : ∀ site creator ws opening,
      VerifiedSaplingCreator sha hash (blocks.take n) w.path.position.toNat w.oldCommitment.u site creator model ws opening →
      ¬ SaplingOpening.BindingFailure opening w) :
    ∃ site creator ws opening,
      VerifiedSaplingCreator sha hash (blocks.take n) w.path.position.toNat w.oldCommitment.u site creator model ws opening ∧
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
    accepted.matchCreator atCut initial origin (modern site origin) meaning (fun creator => events site creator origin)
  have agree := outcome.resolve_right fun failure => failure.elim (unambiguous _ _ _ _ verified) (binding _ _ _ _ verified)
  exact ⟨site, creator, ws, opening, verified, agree, accepted.freshParent, accepted.selected.state, accepted.equations,
    accepted.nullifier, accepted.signatureValid, accepted.selected.accounting, accepted.transactionAccounting.1,
    accepted.installedBalance⟩

end AcceptedSaplingLifecycle
end Zcash.Validation.Historical.UtxoProvenance
