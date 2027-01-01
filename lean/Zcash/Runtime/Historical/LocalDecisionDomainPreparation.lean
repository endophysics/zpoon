module

public import Zcash.Runtime.Historical.LocalHeaderPreparation
public import Zcash.Validation.Historical.JoinSplitPlan.LocalAuthorization
import all Zcash.Runtime.Historical.WorkerPreparation
import all Zcash.Runtime.Historical.LocalSourcePreparation
import all Zcash.Runtime.Historical.BranchRuntime
import all Zcash.Chain.Historical.BranchExec
import all Init.System.ST

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.LocalSource

open Zcash.Chain.Historical.Branch
open Zcash.Validation.Historical Zcash.Primitives Zcash.Primitives.Historical Zcash.Upgrades.Historical
open JoinSplitPlan (Ed25519Deployment)
open WorkerReplay WorkerPreparation

/-- The selected deployment and original mixed-wire projection, with the
bounds and cache geometry needed by staged preparation. Neither the claimed
transaction root, consensus header, transaction fold nor any authorizer
result is assumed valid. `commitments` computes both original roots; it
need not agree with the header. -/
structure DecisionFrame (sdk : Ed25519Deployment) (parent : State) (input : Input)
    (era : Era) (commitments : MixedBlockCommitments.Result) : Prop where
  deployment : sourceEraAt parent.profile.consensus (parent.height + 1) = some era ∧
    SourceSupportedNext parent.profile.consensus parent.height era ∧ sdk.supports era = true
  original : MixedBlockCommitments.Source Sha256.hash Blake2b256.hash (cursor input) commitments
  nonempty : commitments.projection.block.transactions ≠ []
  rawSize : input.raw.size ≤ Zcash.Types.maxBlockBytes
  geometry : ParentGeometry parent (policy parent.profile.consensus (parent.height + 1) era)

/-- The candidate identifies the supplied parent and its original receipt
clock is eligible. Wrong-parent and receipt-clock stops are therefore not
interpreted as consensus failures. This does not assume valid consensus
time, target, Merkle root, transactions, authorization, or completion. -/
structure LocalDecisionDomain (sdk : Ed25519Deployment) (parent : State) (input : Input)
    (era : Era) (commitments : MixedBlockCommitments.Result) : Prop
    extends DecisionFrame sdk parent input era commitments where
  parentHash : commitments.projection.block.parentHash = parent.tip
  clock : SourceLocalFuture commitments.projection.block.time input.receivedAt
    parent.profile.consensus.exceptions.localFutureSeconds

private theorem DecisionFrame.stagedDecode {sdk parent input era commitments job}
    (domain : DecisionFrame sdk parent input era commitments) :
    MixedBlockCommitments.Staged.decodeExactM (m := Id) (Sha256.Batch.ideal Sha256.hash)
      (Blake2b256.Batch.ideal Blake2b256.hash) job (cursor input) = .ok commitments := by
  have decoded := decode_of_source domain.original domain.nonempty domain.rawSize
  obtain ⟨plan, _, wire, framed, _, assembly⟩ := domain.original.projection
  have planned := MixedBlockProjection.planExact_complete wire framed
  have bound := plan_envelope Blake2b256.hash wire framed domain.rawSize
  have viewLength := domain.original.projection.occurrence_lengths
  rw [congrArg MixedBlockProjection.Projection.view assembly] at viewLength
  have nonempty : 0 < plan.view.transactions.length := viewLength.symm ▸ List.length_pos_iff.mpr domain.nonempty
  have bounded := block_occurrence_bound wire domain.rawSize
  have count : MixedBlockCommitments.checkCount plan.view.transactions.length = .ok () := by
    simp [MixedBlockCommitments.checkCount, Nat.ne_of_gt nonempty, Nat.not_lt_of_ge bounded]
  exact (MixedBlockCommitments.Staged.decodeExactM_truthful Sha256.hash Blake2b256.hash _ _ job
    planned count bound.resource (Sha256.Batch.ideal_truthful Sha256.hash)
    (Blake2b256.Batch.ideal_truthful Blake2b256.hash) commitments).mpr decoded

/-- The actual issued local preparation runs the ordinary transition on the
exact independently described projection. This equation covers success *and*
failure and requires no predicted preparation or checker answer. -/
theorem DecisionFrame.prepareAt {sdk era commitments p} {b : Backend Transport} {c : Controller} {x : Input}
    (domain : DecisionFrame sdk c.active.state x era commitments) (valid : StateInvariant c.active.state)
    (digests : LocalDigests p b) (sha : p.sha = Sha256.hash) (blake : p.blake = Blake2b256.hash) (s : World) :
    (prepareM b c x).run s = .ok (.ok (MixedBlockValidation.prepareFromResult c.active.state commitments x.receivedAt)) s := by
  obtain ⟨_,_,early⟩ := header_policy_of_source valid.profile domain.deployment.1 domain.deployment.2.1.1
  obtain ⟨t, ran, same⟩ := (WorkerPreparation.decode p b x).2 s (· = s) (digests.deliver rfl)
  subst t
  change MixedBlockCommitments.Staged.decodeExactM b.sha b.blake b.job (cursor x) s = .ok (.ok
    (MixedBlockCommitments.Staged.decodeExactM (m := Id) (Sha256.Batch.ideal p.sha)
      (Blake2b256.Batch.ideal p.blake) b.job (cursor x))) s at ran
  rw [sha, blake, domain.stagedDecode] at ran
  unfold cursor at ran
  simp only [prepareM, MixedBlockValidation.prepareExactM, early, Bool.false_eq_true, ↓reduceIte]
  change EST.bind _ _ s = _
  simp only [EST.bind, ran, ExceptT.bindCont]
  rfl

/-- The pure source preparation uses the same original projected value.
This bridge is independent of the worker and covers either outcome. -/
theorem DecisionFrame.prepare {sdk parent input era commitments}
    (domain : DecisionFrame sdk parent input era commitments) (valid : StateInvariant parent) :
    MixedBlockValidation.prepare Sha256.hash Blake2b256.hash parent (cursor input) input.receivedAt =
      MixedBlockValidation.prepareFromResult parent commitments input.receivedAt := by
  obtain ⟨_,_,early⟩ := header_policy_of_source valid.profile domain.deployment.1 domain.deployment.2.1.1
  simp [MixedBlockValidation.prepare, early, decode_of_source domain.original domain.nonempty domain.rawSize,
    bind, Except.bind, Except.mapError]

end Zcash.Runtime.Historical.BranchProbe.LocalSource
