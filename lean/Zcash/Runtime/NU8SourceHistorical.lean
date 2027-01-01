import Zcash.Runtime.NU8SourceHistoricalPreparation
import Zcash.Runtime.NU8SourceHistoricalAction
import Zcash.Runtime.NU8SourceHistoricalItinerary
import Zcash.Runtime.NU8SourceHistoricalState
import Zcash.Runtime.Historical.LocalSourceCore
import Zcash.Runtime.Historical.LocalOriginalGatesAction
import Zcash.Primitives.Sha256.Proofs

namespace Zcash.Runtime.NU8Capacity.SourceHistorical

open Zcash.Experimental.NU8.Acceptance (Meaning)
open Zcash.Primitives Zcash.Primitives.Historical Zcash.Validation.Historical
open Zcash.Runtime.Historical Zcash.Chain.Historical
open BranchProbe.LocalSource BranchProbe.LocalOriginalRows
open MixedBlockValidation (Accepted PreparedSource)

/-- Source geometry for the single original command, independent of both
staged dispatch and its execution coordinates. The checked decoder selects
exactly the plan to which this resource premise applies. -/
def StagedBounds (x : Branch.Input) : Prop :=
  ∀ plan : MixedBlockProjection.Plan,
    Zcash.Block.Supported.ViewWireSpec (cursor x) plan.view {cursor x with position := (cursor x).limit} →
    plan.Framed → MixedBlockCommitments.Staged.ResourceBound plan

theorem StagedBounds.forPlan {x} (h : StagedBounds x) {plan}
    (parsed : MixedBlockProjection.planExact (cursor x) = .ok plan) :
    MixedBlockCommitments.Staged.ResourceBound plan := by
  obtain ⟨wire, framed⟩ := MixedBlockProjection.planExact_sound parsed
  exact h plan wire framed

/-- Exact source conditions of the actual finisher, other than the ordered
JoinSplit association proved by the adapter. `receipts` is its materialized
packet and `folded` the unmodified fold, before the Sprout writer override. -/
structure FinishFacts (m : Meaning) (scope : MixedBlockValidation.Prepared) (receipts : List Receipt)
    (result : Accepted) (folded : Completion) : Prop where
  scope_eq : result.checked.scope = scope
  receipts_eq : result.receipts = receipts
  header : MixedBlockValidation.HeaderSource Blake2b256.Model.hash result.checked
  sigops : HistoricalFinish.SigopsSource scope receipts
  ironwoodRecovery : HistoricalFinish.Ironwood.Source m.recovery scope receipts folded.ironwoodRecovered
  saplingRecovery : HistoricalFinish.Sapling.Source scope receipts folded.recovered
  orchard : HistoricalFinish.NoteSource m scope.prepared scope.commitments.projection folded
  sapling : HistoricalFinish.SaplingSource m scope.prepared scope.commitments.projection folded
  authorization : HistoricalFinish.AuthorizationSource (.actionFull true) scope receipts
  history : HistoricalFinish.HistorySource scope result

/-- One source-valid occurrence on the dedicated local route. Every premise
is at the original parent, original block bytes and source successor, not a
returned child or successful executable validator. `finish` describes the
consensus finish conditions on the unique ordered source fold; its packet,
fold and coordinates are produced below, never supplied by a service. -/
structure Allowed (m : Meaning) (sdk : JoinSplitPlan.Ed25519Deployment)
    (sapling : SaplingGroth16.Keys) (phgr : PHGR.SelectedKey) (groth : Groth16.SelectedSproutKey)
    (c : Branch.Controller) (x : Branch.Candidate) (scope : MixedBlockValidation.Prepared)
    (result : Accepted) : Prop where
  core : ∃ sprout, TransitionCore sdk c.active.state x.source scope sprout result.completion result.after
  wire : x.receipts = []
  sapling : BranchProbe.LocalOriginalGates.SaplingSource sapling scope
  action : BranchProbe.LocalOriginalGates.ActionSource scope
  joinsplit : JoinSplitSource sdk phgr groth scope
  state : StateSource scope
  finish : ∀ inventory,
    JoinSplitPlan.plan Sha256.hash Blake2b256.hash scope.prepared scope.commitments.projection = .ok inventory →
    ∀ (produced : LocalState.Produced (coveredPlan scope)) (packet : LocalState.Materialized (coveredPlan scope))
      (tree : LocalTrees.Result scope) folded,
    (coveredPlan scope).produce = .ok produced →
    (coveredPlan scope).materialize produced (inventory.calls.map callReceipt) = .ok packet →
    produced.trees = some tree →
    SourceReceiptCompletion scope.prepared (coveredPlan scope).jobs packet.receipts 0 folded →
    FinishFacts m scope packet.receipts result folded ∧
      HistoricalFinish.SproutSource scope (some tree.sproutReady) folded result.completion

private theorem LocalProfile.plan {m p sdk sapling phgr groth} (profile : LocalProfile m p sdk sapling phgr groth)
    (scope : MixedBlockValidation.Prepared) : BranchProbe.localPlan p policy.mode scope = coveredPlan scope := by
  simp [BranchProbe.localPlan, coveredPlan, policy, NU8Acceptance.historicalAction, profile.state, profile.sapling,
    Ironwood.ProofMode.receiptMode, ExecutionConfig.authorization]

theorem Allowed.preparation {m sdk sapling phgr groth c x scope result}
    (valid : Allowed m sdk sapling phgr groth c x scope result) : Preparation c.active.state x.source scope := by
  obtain ⟨_, core⟩ := valid.core
  exact core.preparation

private theorem prepInputs {m p sdk sapling phgr groth c x scope result}
    (profile : LocalProfile m p sdk sapling phgr groth)
    (valid : Allowed m sdk sapling phgr groth c x scope result) :
    HistoricalPrepare.Inputs m.sha c.active.state (cursor x.source) x.source.receivedAt scope := by
  have shaEq : Sha256.hash = Sha256.Model.hash := funext Sha256.hash_eq_model
  rw [profile.sha, ← shaEq]
  exact preparationInputs valid.preparation valid.preparation.ordinary

set_option maxHeartbeats 800000 in
/-- Construct the selected local candidate with its exact scheduled residual,
and discharge the finish obligation on the packet the actual worker makes. -/
theorem Allowed.candidateSource {m p sdk sapling phgr groth c x scope result}
    (valid : Allowed m sdk sapling phgr groth c x scope result)
    (profile : LocalProfile m p sdk sapling phgr groth) :
    ∃ residual, HistoricalLocalCandidateSource m p (.local sdk) policy c x scope residual
      (· = successor c x result) := by
  have prepared := valid.preparation.original
  have ordinary := valid.preparation.ordinary
  obtain ⟨_, core⟩ := valid.core
  have era : (ExecutionConfig.local sdk).supportsEra scope.prepared.era = true := core.era
  have planEq := profile.plan scope
  obtain ⟨inventory, planned, normalized, shapes, clean⟩ := scheduledRows (scope := scope)
    planEq profile.state profile.groth profile.phgr profile.signatures prepared ordinary era valid.joinsplit
  let residual := inventory.calls.map callReceipt
  refine ⟨residual, ⟨prepInputs profile valid, ?_, ?_, era, ?_, ?_, shapes, clean, ?_⟩⟩
  · intro a selected mode
    cases Option.some.inj selected
    exact valid.action.realize prepared valid.preparation.fold valid.preparation.transactions
  · refine ⟨?_, ?_⟩
    · intro keys selected
      cases Option.some.inj (profile.sapling.symm.trans selected)
      exact valid.sapling.realize prepared valid.preparation.fold valid.preparation.transactions
    · intro a selected wrong
      cases Option.some.inj selected
      rcases wrong with wrong | wrong <;> contradiction
  · rw [planEq]
    exact valid.state.input prepared.binding.2.2.2 core.trees.1
  · change HistoricalNormalizationSource p .fullLocal scope x.receipts (inventory.calls.map callReceipt)
    rw [valid.wire]
    exact normalized
  · have shaEq : Sha256.hash = Sha256.Model.hash := funext Sha256.hash_eq_model
    have blakeEq : Blake2b256.hash = Blake2b256.Model.hash := funext fun p => funext (Blake2b256.hash_eq_model p)
    have projection := prepared.commitments.projection
    rw [shaEq, blakeEq, ← profile.sha] at projection
    have original : PreparedSource m.sha Blake2b256.Model.hash c.active.state (cursor x.source) x.source.receivedAt scope := by
      simpa only [profile.sha, ← shaEq, ← blakeEq] using prepared
    have shaped : ExactNativeReceiptShapes scope.prepared (coveredPlan scope).residualJobs residual := by
      rw [← planEq]
      exact shapes
    dsimp only [BranchProbe.localPlan, policy, NU8Acceptance.historicalAction, Ironwood.ProofMode.receiptMode]
    rw [profile.state, profile.sapling]
    intro produced packet tree folded made woven picked completed
    have chosen := LocalState.Plan.produce_source made
    have aligned := (LocalState.Plan.materialize_source_shapes original made woven shaped).1
    have fold := completeReceipts_success_source_completion _ _ _ _ _ completed
    obtain ⟨finish, sprout⟩ := valid.finish inventory planned produced packet tree folded made woven picked fold
    have join : HistoricalFinish.JoinSplitSource m scope packet.receipts := by
      refine ⟨⟨cursor x.source, projection⟩, ?_⟩
      intro actual computed
      rw [← blakeEq] at computed
      have same : actual = inventory := Except.ok.inj (computed.symm.trans planned)
      subst actual
      rw [alignedJoinSplits chosen.slots aligned]
      exact inventoryMatches (inventory := inventory) (fun _ mem => callKind_of_plan planned mem)
    refine ⟨result, ?_, sprout, rfl⟩
    change HistoricalFinish.Source m (historicalReceiptMode p (some policy)) scope packet.receipts result folded
    rw [profile.receiptMode]
    exact ⟨finish.scope_eq, finish.receipts_eq, finish.header, finish.sigops, finish.ironwoodRecovery,
      finish.saplingRecovery, finish.orchard, finish.sapling, finish.authorization, join, finish.history⟩

/-- Only issuer/trace allocation and diagnostic output remain operational. -/
structure AttemptTurns (p : BranchProbe.Providers) (c : Branch.Controller) (x : Branch.Candidate)
    (s : World) (live : World → Prop) : Prop where
  allocate : live s → HistoricalLocalBackendTurns p live s
  report : ∀ (ok : Branch.Checked c x) w, live w → At (historicalReport p policy.mode ok) w (fun _ z => live z)

theorem Allowed.service {m p sdk sapling phgr groth c x scope result s live}
    (valid : Allowed m sdk sapling phgr groth c x scope result)
    (profile : LocalProfile m p sdk sapling phgr groth)
    (turns : AttemptTurns p c x s live) (bounds : StagedBounds x.source) :
    HistoricalLocalAttemptService m p (.local sdk) policy c x s live (· = successor c x result) := by
  obtain ⟨residual, source⟩ := valid.candidateSource profile
  exact ⟨profile.mode, turns.allocate, fun _ ran => bounds.forPlan ran, ⟨scope, residual, source⟩, turns.report⟩

/-- The selected checker returns, records and prepares the exact source
successor in its actual world. No acceptance or decoder result is supplied. -/
theorem Allowed.attempt {m p sdk sapling phgr groth c x scope result s live limit}
    (valid : Allowed m sdk sapling phgr groth c x scope result)
    (profile : LocalProfile m p sdk sapling phgr groth)
    (turns : AttemptTurns p c x s live) (bounds : StagedBounds x.source)
    (room : c.generation < limit) (initial : live s) :
    At (BranchProbe.attemptWith p limit id true (some policy) c x) s (fun output t =>
      live t ∧ ∃ ok, output = .ok ok ∧ (Branch.install ok).active = successor c x result ∧
      ok.result = result ∧ Selection.HistoricalSource (.actionFull true) m (Branch.recorded ok) true) := by
  refine (historical_local_attempt_complete (valid.service profile turns bounds) room initial).weaken ?_
  rintro _ _ ⟨alive, ok, rfl, next, original, _, job, noteJob, sprout, picked, computed⟩
  have exactResult : ok.result = result := by
    have head := congrArg (fun p : Branch.Path => p.records.head?.map Branch.Edge.result) next
    exact Option.some.inj head
  rw [profile.receiptMode] at original computed
  exact ⟨alive, ok, rfl, next, exactResult, .selected original picked computed⟩

end Zcash.Runtime.NU8Capacity.SourceHistorical
