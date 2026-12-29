module

public import Zcash.Chain.Historical.SproutLocalJoinSplit

public section

namespace Downstream.SproutJoinSplit

open Zcash.Chain.Historical.Branch
open Zcash.Pools.Sprout.Statement
open Zcash.Validation.Historical Zcash.Validation.Historical.MixedBlockValidation
open JoinSplitPlan (CircuitModel Ed25519Adapter TransactionCalls ProofCall)

/-- Read one original JoinSplit at the retained block occurrence. The example
uses the actual receipt guard for its one transaction authorization and its
separate proof. It makes no general PHGR soundness claim: the caller supplies
extraction for the selected proof, not for the historical proof system. -/
theorem retainedStatement {p script path} (history : SproutHistory p script path)
    {edge : Edge} (retained : edge ∈ path.records) {index : Nat} {site : SproutSource.Occurrence}
    (original : (SproutSource.fromOriginal edge.result.commitments.projection)[index]? = some site)
    {native} (provider : JoinSplitProvider native edge.before
      (edge.source.raw.extract 0 edge.source.raw.size) edge.result)
    (circuit : CircuitModel) (adapter : Ed25519Adapter) (sha512 : Ed25519.Sha512)
    (meaning : ∀ (tx : TransactionCalls) (proof : ProofCall), proof.site = site →
      CheckedJoinSplit p.blake edge.result tx proof →
      tx.authorization.AdapterMeaning native adapter sha512 ∧
        proof.Extracts native circuit ∧ proof.CircuitCorrespondence circuit) :
    ∃ tx proof, proof.site = site ∧ CheckedJoinSplit p.blake edge.result tx proof ∧
      tx.authorization.input.key = tx.authorization.authorization.publicKey.extract edge.source.raw ∧
      proof.input.proof = proof.proofSpan.extract edge.source.raw ∧
      adapter.Valid sha512 tx.authorization.input ∧ JoinSplitEffects edge.before edge.result site ∧
        ∃ w, Holds proof.input.inputs w ∧
          w.hiddenDelta = site.description.fields.vpubOld - site.description.fields.vpubNew := by
  obtain ⟨tx, proof, same, checked, _⟩ := history.checkedJoinSplit retained (List.mem_of_getElem? original)
  obtain ⟨signature, extract, correct⟩ := meaning tx proof same checked
  have source := (history.edgeSource retained).1
  obtain ⟨_, comparison, plannedTx⟩ := checked.inventory
  have plan := (JoinSplitPlan.check_success comparison).1
  have projection := source.prepared.commitments.projection
  obtain ⟨_, _, _, originalKey, _, _⟩ := JoinSplitPlan.authorization_source projection plan plannedTx
  obtain ⟨_, _, _, _, _, originalProof, _, _, _, _, _, _⟩ :=
    JoinSplitPlan.proof_bytes_source projection plan plannedTx checked.row
  obtain ⟨authorized, effects, _, w, _, _, statement, delta, _⟩ := checked.statement source
    (history.edgeBeforeInvariant retained) provider signature extract correct
  exact ⟨tx, proof, same, checked, originalKey, originalProof, authorized, same ▸ effects, w, statement, same ▸ delta⟩

/-- A published JoinSplit keeps the exact original authorization bytes and
its own public value effect. New occurrences obtain adapter validity from
the selected checker; the consumer supplies no native signature meaning. -/
theorem publishedAuthorization {p script mode c keys blocks}
    (prior : LocalSignatureHistory p script mode.deployment c.active)
    (done : (switchM (validateSproutLocalSignatures p mode script) c keys blocks).failure = none)
    {edge : Edge}
    (retained : edge ∈ (switchM (validateSproutLocalSignatures p mode script) c keys blocks).published.active.records)
    {index : Nat} {site : SproutSource.Occurrence}
    (original : (SproutSource.fromOriginal edge.result.commitments.projection)[index]? = some site) :
    ∃ (tx : TransactionCalls) (row : ProofCall) (view : JoinSplitPlan.TransactionView),
      row.site = site ∧ CheckedJoinSplit p.blake edge.result tx row ∧
      edge.result.commitments.projection.view.transactions[site.txIndex]? = some view.supported ∧
      tx.authorization.input.key = tx.authorization.authorization.publicKey.extract edge.source.raw ∧
      tx.authorization.input.signature = tx.authorization.authorization.signature.extract edge.source.raw ∧
      JoinSplitPlan.SigningSource Zcash.Primitives.Sha256.hash p.blake edge.result.prepared.era
        view tx.authorization.input.message ∧
      (mode.deployment.adapter edge.result.prepared.era).Valid Ed25519.concreteSha512 tx.authorization.input ∧
      JoinSplitEffects edge.before edge.result site := by
  obtain ⟨tx, row, same, checked, authorized, effects⟩ :=
    switchSproutLocalSignatures_authorization prior done retained (List.mem_of_getElem? original)
  have history := switchSproutLocalSignatures_history prior done
  have source := (history.sprout.edgeSource retained).1
  obtain ⟨_, comparison, plannedTx⟩ := checked.inventory
  obtain ⟨view, atTx, _, key, sig, message⟩ := JoinSplitPlan.authorization_source
    source.prepared.commitments.projection (JoinSplitPlan.check_success comparison).1 plannedTx
  have indexEq := checked.source.2.2.2.1.symm.trans checked.source.2.2.2.2.2
  rw [← indexEq, same] at atTx
  exact ⟨tx, row, view, same, checked, atTx, key, sig, message, authorized, effects⟩

end Downstream.SproutJoinSplit
