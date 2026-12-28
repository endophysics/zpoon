module

public import Zcash.Chain.Historical.SaplingLifecycle

public section

namespace Downstream.V4SaplingLifecycle

open Zcash.Types Zcash.Primitives Zcash.Primitives.Historical Zcash.Pools.Sapling.Statement
open Zcash.Validation.Historical UtxoProvenance Zcash.Chain.Historical
open SaplingTreeValidation (InitialRootAgreement)
open Zcash.Primitives.Pedersen.Protocol (tree)
open SaplingAuthorization (outputKey)

/-- Read the Spend and its integer consequence from the actually published
V4 edge. The registered anchor comes from the chosen Spend, not from a
transaction-wide anchor, and the same assignment contributes its own net. -/
theorem publishedV4Spend {p : Branch.Interpreters} {root : Branch.Path} {book : Selection.Book}
    {check : Branch.Checker Id} {key : Selection.Ticket} {heightIndex ordinal index : Nat} {edge : Branch.Edge}
    {tx : Transaction} {view : Zcash.Transaction.V4.View} {spend : Zcash.Pools.Sapling.Spend} {model alg red}
    (managed : Selection.Managed p root book) (sound : Branch.Refines p check)
    (fixed : p.pedersen = tree) (success : (Selection.publish check book key).status = .published)
    (owned : (Selection.publish check book key).book.current.active.records.reverse[heightIndex]? = some edge)
    (initial : InitialRootAgreement tree edge.before.profile)
    (atTx : edge.result.commitments.projection.block.transactions[ordinal]? = some tx)
    (indexed : edge.result.commitments.projection.view.transactions[ordinal]? = some (.v4 view))
    (atRow : tx.saplingSpends[index]? = some spend)
    (events : SaplingV4EventsAt model alg red p.sha p.blake edge.before edge.source.raw edge.source.receivedAt
      edge.result ordinal tx view) :
    let path := (Selection.publish check book key).book.current.active
    let txs := edge.result.commitments.projection.block.transactions
    ∃ call ws w n cut,
      RetainedV4SaplingLifecycle p.sha p.blake p.sinsemilla path heightIndex edge ordinal index tx view spend
        call model alg red ws w ∧
      RetainedSaplingAnchor p.sha p.blake ((Branch.occurrences path).take heightIndex) edge.before
        spend.anchor call.inputs.anchor n cut ∧
      call.row.anchor = spend.anchor ∧ edge.before.sapling.nullifiers[spend.nullifier]? = none ∧
      SaplingV4.SpendValid call.transcript.source.policy Coordinates.group red call.inputs.rk
        call.transcript.plan.message (call.row.spendAuthSigSpan.extract edge.source.raw) ∧
      edge.result.after.sapling.valueBalance = edge.before.sapling.valueBalance -
        ((txs.take ordinal).map Transaction.saplingBalance).sum - ws.net -
        ((txs.drop (ordinal + 1)).map Transaction.saplingBalance).sum := by
  obtain ⟨call, ws, w, selected⟩ := publishedV4SaplingLifecycle managed sound fixed success owned initial atTx indexed atRow events
  obtain ⟨n, cut, anchor⟩ := selected.accepted.someAnchor
  exact ⟨call, ws, w, n, cut, selected, anchor, (congrArg Zcash.Pools.Sapling.Spend.anchor selected.accepted.serial).symm,
    selected.accepted.freshParent, selected.accepted.signatureValid, selected.accepted.installedBalance⟩

/-- An actual V5/V6 Spend obtains the proof-only certificate at the leaf its
own positive witness used. Reading V4 from that creator's original projection
selects the V4 transcript, never a compatibility conversion to V5. -/
theorem modernSpendCreator {sha hash sinsemilla path heightIndex edge ordinal index tx view spend call model ws w n cut}
    (selected : RetainedSaplingLifecycle sha hash sinsemilla path heightIndex edge ordinal index tx view spend call model ws w)
    (anchor : RetainedSaplingAnchor sha hash ((Branch.occurrences path).take heightIndex) edge.before
      spend.anchor call.inputs.anchor n cut)
    (initial : InitialRootAgreement tree edge.before.profile) (positive : w.value ≠ 0)
    (noCollision : ¬ SaplingPathCollision (((Branch.occurrences path).take heightIndex).take n) w)
    {v4 : SaplingV4.ProofModel}
    (events : ∀ site creator, SaplingOutputAt sha hash (((Branch.occurrences path).take heightIndex).take n)
      w.path.position.toNat w.oldCommitment.u site →
      SelectedSaplingCreator sha hash (((Branch.occurrences path).take heightIndex).take n) site creator →
      SaplingCreatorEvents (model.creatorModel v4) creator) :
    ∃ site creator assignment opening,
      VerifiedSaplingCreator sha hash (((Branch.occurrences path).take heightIndex).take n) w.path.position.toNat
        w.oldCommitment.u site creator (model.creatorModel v4) assignment opening ∧
      (∀ projection (v4View : Zcash.Transaction.V4.View),
        MixedBlockProjection.Source sha hash ⟨site.block.raw, 0, site.block.raw.size⟩ projection →
        projection.view.transactions[site.ordinal]? = some (.v4 v4View) →
        ∃ source receipt plan, creator.verification = .v4 source receipt plan ∧ source.transaction = v4View ∧
          v4.proofs ⟨source, receipt, plan⟩ = some assignment ∧
          model.algorithms.outputProof outputKey creator.inputs.instanceValues (creator.proof.extract site.block.raw) ∧
          OutputMeaning Coordinates.group Concrete.primitives creator.inputs opening) := by
  obtain ⟨site, origin⟩ := (selected.accepted.originOrCollision anchor positive).resolve_right noCollision
  obtain ⟨creator, assignment, opening, certified, _⟩ :=
    selected.accepted.matchCreator anchor initial origin (events site · origin)
  refine ⟨site, creator, assignment, opening, certified, ?_⟩
  intro projection v4View original indexed
  obtain ⟨source, receipt, plan, exactV4, transaction⟩ := certified.callAt.v4 original indexed
  have returned := certified.returned
  rw [exactV4] at returned
  exact ⟨source, receipt, plan, exactV4, transaction, returned, certified.opening.verifiedProof, certified.meaning⟩

end Downstream.V4SaplingLifecycle
