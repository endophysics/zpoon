module

public import Zcash.Runtime.Historical.RedJubjub.LocalCompletenessReplay
public import Zcash.Runtime.Historical.RedJubjub.LocalCompletenessStaged
public import Zcash.Runtime.Historical.LocalStartupProofs
public import Zcash.Runtime.Historical.WorkerAttempt
import all Zcash.Runtime.Historical.MixedBlockProbe
import all Zcash.Runtime.Historical.RedJubjub.CoveredExecution
import all Zcash.Runtime.Historical.RedJubjub.CoveredPublication
import all Zcash.Runtime.Historical.RedJubjub.StagedPublication
import all Zcash.Runtime.Historical.RedJubjub.Gate
import all Zcash.Runtime.Historical.SaplingTreePureReplay
import all Zcash.Runtime.Historical.BranchRuntime
import all Zcash.Runtime.Historical.ExecutionConfig
import all Zcash.Runtime.Historical.JoinSplitProofs
import all Zcash.Runtime.Historical.NoteTreeWire
import all Zcash.Validation.Historical.MixedBlockValidationExec
import all Zcash.Validation.Historical.ConcreteBlakeExec
import Zcash.Primitives.Blake2b256.Proofs
import Zcash.Validation.Historical.LocalTreesProofs
import Zcash.Validation.Historical.ConcretePedersen
import Zcash.Validation.Historical.SinsemillaExchange
import all Init.System.ST

public section

namespace Zcash.Runtime.Historical.RedJubjub.LocalCompleteness

open Zcash.Types Zcash.Validation.Historical Zcash.Validation.Historical.Ironwood
open Zcash.Primitives Zcash.Primitives.Historical Zcash.Chain.Historical.Branch
open BranchProbe (Providers LocalSelection)
open BranchProbe.WorkerPreparation (plan_envelope)
open BranchProbe.WorkerReplay (World)
open MixedBlockProbe
open SaplingTreePureReplay (Recorder)

/-- The selected sequential actor has a private authorization observation
cell. This operation only allocates that cell. -/
structure Readback where
  private mk ::
  private ref : IO.Ref AuthorizationReadback

def allocateReadback : BaseIO Readback := Readback.mk <$> IO.mkRef ({} : AuthorizationReadback)

def writeReadback {check} (keys : SaplingGroth16.Keys) (out : Finished check) (cell : Readback) : IO Unit :=
  cell.ref.set ((useLocal check .fullLocal (some keys)).observe out)

/-- The recorder is not populated by any covered local computation. Its exact
host allocation and the two reads reached by direct replay are explicit. -/
def EmptyRecorder (rec : Recorder) (s t : World) : Prop :=
  ∃ u v w, IO.mkRef ([] : List (SaplingTreePureReplay.BlakeKey × Blake2b256.Digest)) s = .mk rec.blake u ∧
    IO.mkRef ([] : List (SaplingTreePureReplay.TreeKey × Option SaplingTreePureReplay.OrchardNode)) u = .mk rec.note v ∧
    IO.mkRef ([] : List (SaplingTreePureReplay.TreeKey × SaplingTreePureReplay.SaplingNode)) v = .mk rec.sapling w ∧
    IO.mkRef false w = .mk rec.invalid t

def ReadEmptyRecorder (rec : Recorder) (s t : World) : Prop :=
  ∃ u, (rec.invalid.get : BaseIO Bool) s = .mk false u ∧
    (rec.blake.get : BaseIO (List (SaplingTreePureReplay.BlakeKey × Blake2b256.Digest))) u = .mk [] t

/-- Only the causal reference and clock services of the covered sequence.
There is no consensus, preparation, finisher, comparison, or file-provider
result in this contract. The readback capability is tied to its recorder. -/
structure Host where
  live : World → Prop
  ready : Recorder → Readback → World → Prop
  allocate : ∀ s, live s → ∃ rec u trace v cell t,
    EmptyRecorder rec s u ∧ IO.mkRef ([] : List Lean.Json) u = .mk trace v ∧
    allocateReadback v = .mk cell t ∧ ready rec cell t
  write : ∀ {check} keys (out : Finished check) rec cell s, ready rec cell s →
    ∃ t, writeReadback keys out cell s = .ok () t ∧ ready rec cell t
  read : ∀ rec cell s, ready rec cell s → ∃ t, ReadEmptyRecorder rec s t ∧ ready rec cell t
  clock : ∀ rec cell s, ready rec cell s → ∃ n t, (liftM IO.monoNanosNow : IO Nat) s = .ok n t ∧ ready rec cell t
  retire : ∀ rec cell s, ready rec cell s → live s

def coveredProofKeys (deployment : JoinSplitPlan.Ed25519Deployment)
    (groth16 : Groth16.SelectedSproutKey) (phgr : PHGR.SelectedKey) :
    JoinSplitProofs.CoveredKeys (.local deployment) := ⟨groth16, phgr⟩

private theorem configuredRoute_eq (deployment : JoinSplitPlan.Ed25519Deployment)
    (groth16 : Groth16.SelectedSproutKey) (phgr : PHGR.SelectedKey) :
    (coveredProofKeys deployment groth16 phgr).route = ⟨.standalone groth16, .standalone phgr⟩ := rfl

theorem coveredProofRoute (deployment : JoinSplitPlan.Ed25519Deployment)
    (groth16 : Groth16.SelectedSproutKey) (phgr : PHGR.SelectedKey) :
    (coveredProofKeys deployment groth16 phgr).route = ⟨.standalone groth16, .standalone phgr⟩ :=
  configuredRoute_eq deployment groth16 phgr

private theorem bindIO (x : IO α) (next : α → IO β) (s : World) :
    (x >>= next) s = EST.bind x next s := rfl

theorem bindAt {x : IO α} {next : α → IO β} {s u t : World} {value : α} {out : β}
    (first : x s = .ok value u) (last : next value u = .ok out t) :
    (x >>= next) s = .ok out t := by
  simp only [bindIO, EST.bind, first, last]

private theorem ioPure (value : α) (s : World) : (pure value : IO α) s = .ok value s := rfl

theorem pureAt (value : α) (s : World) : (pure value : IO α) s = .ok value s := ioPure value s

private theorem liftBase {x : BaseIO α} {s t : World} {value : α} (ran : x s = .mk value t) :
    (liftM x : IO α) s = .ok value t := by
  change BaseIO.toEIO x s = _
  unfold BaseIO.toEIO
  rw [ran]

private theorem readbackAllocated {s t cell} (ran : allocateReadback s = .mk cell t) :
    (liftM (IO.mkRef ({} : AuthorizationReadback)) : IO (IO.Ref AuthorizationReadback)) s = .ok cell.ref t := by
  cases h : (IO.mkRef ({} : AuthorizationReadback)) s with
  | mk value u =>
    change (match IO.mkRef ({} : AuthorizationReadback) s with
      | .mk a w => ST.Out.mk (Readback.mk a) w) = _ at ran
    rw [h] at ran
    cases ran
    exact liftBase h

local instance : LawfulMonad IO := by
  refine LawfulMonad.mk' _ ?_ ?_ ?_
  · intro α x
    funext s
    change EST.bind x EST.pure s = x s
    unfold EST.bind
    cases x s <;> rfl
  · intros; rfl
  · intro α β γ x f g
    funext s
    change EST.bind (EST.bind x f) g s = EST.bind x (fun y => EST.bind (f y) g) s
    unfold EST.bind
    cases x s <;> rfl

private theorem ioExcept_ok (value : α) (s : World) :
    IO.ofExcept (Except.ok value : Except String α) s = .ok value s := rfl

private theorem makeRecorder {rec s t} (allocated : EmptyRecorder rec s t) :
    SaplingTreePureReplay.create s = .ok rec t := by
  obtain ⟨u, v, w, blake, note, sapling, flag⟩ := allocated
  cases rec
  simp only [SaplingTreePureReplay.create, bindIO, EST.bind, liftBase blake, liftBase note, liftBase sapling,
    liftBase flag]
  rfl

private theorem concreteRecorder {rec s t} (read : ReadEmptyRecorder rec s t) :
    SaplingTreePureReplay.selectedInputs rec (some Sinsemilla.tree) (some Pedersen.Protocol.tree) s =
      .ok (.ok ((fun _ _ => Blake2b256.zero), Sinsemilla.tree, Pedersen.Protocol.tree)) t := by
  obtain ⟨u, invalid, blake⟩ := read
  have flag : (rec.invalid.get : IO Bool) s = .ok false u := liftBase invalid
  have rows : (rec.blake.get : IO (List (SaplingTreePureReplay.BlakeKey × Blake2b256.Digest))) u = .ok [] t :=
    liftBase blake
  simp only [SaplingTreePureReplay.selectedInputs, bindIO, EST.bind, flag, rows, ioPure,
    Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem exactPreparation {before raw time scope}
    (source : MixedBlockValidation.prepare Sha256.hash Blake2b256.hash before ⟨raw, 0, raw.size⟩ time = .ok scope)
    (small : raw.size ≤ maxBlockBytes) (job : Nat) (s : World) :
    prepareLocal job before ⟨raw, 0, raw.size⟩ time s = .ok (.ok scope) s := by
  have front : MixedBlockValidation.nu8Preflight before = false := by
    cases eq : MixedBlockValidation.nu8Preflight before <;>
      simp [MixedBlockValidation.prepare, eq, bind, Except.bind] at source ⊢
  simp only [MixedBlockValidation.prepare, front, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at source
  generalize decoded : MixedBlockCommitments.decodeExact Sha256.hash Blake2b256.hash
    ⟨raw, 0, raw.size⟩ = result at source
  cases result with
  | error => cases source
  | ok c =>
    obtain ⟨plan, planned, count⟩ : ∃ plan,
        MixedBlockProjection.planExact ⟨raw, 0, raw.size⟩ = .ok plan ∧
          MixedBlockCommitments.checkCount plan.view.transactions.length = .ok () := by
      cases planned : MixedBlockProjection.planExact ⟨raw, 0, raw.size⟩ with
      | error => simp [MixedBlockCommitments.decodeExact, planned, bind, Except.bind] at decoded
      | ok plan =>
        cases count : MixedBlockCommitments.checkCount plan.view.transactions.length with
        | error => simp [MixedBlockCommitments.decodeExact, planned, count, bind, Except.bind] at decoded
        | ok => exact ⟨_, rfl, count⟩
    obtain ⟨wire, framed⟩ := MixedBlockProjection.planExact_sound planned
    have bound := plan_envelope Blake2b256.hash wire framed small
    have ran := (MixedBlockCommitments.Staged.decodeExactM_truthful Sha256.hash Blake2b256.hash
      Sha256.Batch.localExchange ConcreteBlake.exchange job planned count bound.resource
      (Sha256.Batch.ideal_truthful _) (Blake2b256.Batch.ideal_truthful _) c).mpr decoded
    change EST.Out.ok (MixedBlockValidation.prepareExactM (m := Id) Sha256.Batch.localExchange
      ConcreteBlake.exchange job before ⟨raw,0,raw.size⟩ time) s = _
    simp only [MixedBlockValidation.prepareExactM, front, Bool.false_eq_true, ↓reduceIte, ran]
    exact congrArg (fun x => EST.Out.ok x s) source

private theorem compareAt {accepted observation s} (eq : HistoricalReplayAgrees accepted accepted)
    (obs : observation = Lean.Json.mkObj [("status", Lean.toJson "ok"),
      ("completionEqual", Lean.toJson true), ("stateEqual", Lean.toJson true), ("headerEqual", Lean.toJson true)]) :
    compareAccepted accepted accepted s = .ok observation s := by
  change _ ∧ _ ∧ _ at eq
  obtain ⟨completion, state, header⟩ := eq
  subst observation
  unfold compareAccepted
  rw [show sameCompletion accepted.completion accepted.completion = true from completion,
    show sameStateFields accepted.after accepted.after = true from state,
    show (accepted.checked.combined == accepted.checked.combined) = true from header]
  rfl

private theorem replayAt {check keys rec trace before cursor time a s t}
    (read : ReadEmptyRecorder rec s t)
    {scope : MixedBlockValidation.Prepared} {sprout : MixedBlockValidation.SproutReady scope} {out : Finished check}
    (prepare : MixedBlockValidation.prepare Sha256.hash Blake2b256.hash before cursor time = .ok scope)
    (ready : MixedBlockValidation.prepareSprout scope = .ok sprout)
    (pureFinish : Ironwood.finishLocalProofs check .fullLocal (some keys) Blake2b256.hash Sinsemilla.tree
      Pedersen.Protocol.tree scope out.result.receipts (some sprout) = .ok out) :
    ∃ observation, replayLocal (useLocal check .fullLocal (some keys)) (ReplayInputs.configured (some rec) trace)
      before cursor time a out s = .ok (out, observation) t := by
  let observation := Lean.Json.mkObj [("status", Lean.toJson "ok"), ("completionEqual", Lean.toJson true),
    ("stateEqual", Lean.toJson true), ("headerEqual", Lean.toJson true)]
  refine ⟨observation, ?_⟩
  have compared := compareAt (s := t) (replayAgrees_refl out.result) (obs := (show observation = _ from rfl))
  have hashEq : Blake2b256.Model.hash = Blake2b256.hash :=
    (funext fun p => funext (Blake2b256.hash_eq_model p)).symm
  have finish : (useLocal check .fullLocal (some keys)).replay Blake2b256.hash Sinsemilla.tree
      Pedersen.Protocol.tree scope out.result.receipts (some sprout) = .ok out := by
    change (Ironwood.finishLocalProofs check .fullLocal (some keys) Blake2b256.hash Sinsemilla.tree
      Pedersen.Protocol.tree scope out.result.receipts (some sprout)).mapError _ = _
    rw [pureFinish]
    rfl
  have result : (useLocal check .fullLocal (some keys)).accepted out = out.result := rfl
  unfold replayLocal
  dsimp only [ReplayInputs.configured]
  simp only [hashEq, ↓reduceIte, ← bind_pure_comp, bindIO, EST.bind, concreteRecorder read, ioExcept_ok, ioPure,
    prepare, ready, Except.mapError, finish, result]
  erw [ioExcept_ok out t]
  dsimp only
  erw [result, compared]

private theorem signatureReplayAt {deployment s} {a : Admission} {out : MixedBlockValidation.Accepted}
    (scripts : ScriptLocal.combined.check out.receipts = true)
    (signed : MixedBlockValidation.localSignatureReceipts (.standalone deployment) a.1
      (JoinSplitSignatures.replayReceipts (.standalone deployment) out.receipts) a.2.2.1 = .ok out.receipts) :
    configuredReplayAction (.local deployment) (.ok a) (.ok out) s = .ok none s := by
  simp only [configuredReplayAction, scripts, ↓reduceIte, replayJoinSplitSignatures,
    show (ExecutionConfig.local deployment).signatureMode = .standalone deployment from rfl, signed, bindIO, EST.bind]
  rfl

private theorem stagedAt {check keys job scope token rows sprout out s t} {cell : Readback}
    (chosen : Ironwood.finishLocalProofsM (m := Id) check .fullLocal (some keys)
      ConcreteBlake.exchange ConcreteBlake.historyExchange ConcreteSinsemilla.exchange ConcretePedersen.exchange
      job job scope rows sprout = .ok out)
    (write : writeReadback keys out cell s = .ok () t) :
    (finishSelected (pure ∘ ConcreteBlake.exchange) (fun c q => pure (ConcreteBlake.historyExchange c q))
      (pure ∘ ConcreteSinsemilla.exchange) (pure ∘ ConcretePedersen.exchange) job job scope rows sprout
      (some (useLocal check .fullLocal (some keys), cell.ref)) token).run s = .ok (.ok (.ok out)) t := by
  have program : Ironwood.finishPreauthorizedM (m := Transport) check .fullLocal (some keys)
      (pure ∘ ConcreteBlake.exchange) (fun c q => pure (ConcreteBlake.historyExchange c q))
      (pure ∘ ConcreteSinsemilla.exchange) (pure ∘ ConcretePedersen.exchange) job job scope token rows sprout =
      pure (.ok out) := by
    rw [Ironwood.finishPreauthorizedM_eq token, stagedLocalPure, chosen]
  unfold finishSelected useLocal
  simp only [program, pure_bind]
  change (ExceptT.lift (writeReadback keys out cell) >>= fun _ => pure (.ok out) :
    Transport (Except MixedBlockValidation.Error (Finished check))).run s = _
  rw [ExceptT.run_bind_lift, bindIO]
  simp only [EST.bind, write, ExceptT.run_pure, ioPure]
  rfl

private theorem statePacket {providers scope captured rows} (schedule : BranchProbe.WorkerAuthorization.StateRows
    providers scope captured rows) (enabled : providers.state.enabled = true) :
    ∃ (out : LocalState.Produced ⟨providers.state, providers.receiptMode, scope⟩)
      (packet : LocalState.Materialized ⟨providers.state, providers.receiptMode, scope⟩),
      LocalState.Plan.produce ⟨providers.state, providers.receiptMode, scope⟩ = .ok out ∧
      LocalState.Plan.materialize ⟨providers.state, providers.receiptMode, scope⟩ out captured = .ok packet ∧
      packet.receipts = rows := by
  cases schedule with
  | external off => rw [enabled] at off; cases off
  | assembled _ made woven => exact ⟨_, _, made, woven, rfl⟩

private theorem producedSprout {scope} {out : LocalState.Produced (historicalCoveredPlan scope)}
    (made : (historicalCoveredPlan scope).produce = .ok out) :
    ∃ ready, MixedBlockValidation.prepareSprout scope = .ok ready ∧ out.sprout = some ready := by
  have sources := (LocalState.Plan.produce_source made).trees
  change ∃ tree, LocalTrees.produce scope = .ok tree ∧ out.trees = some tree at sources
  obtain ⟨tree, computed, opened⟩ := sources
  have pure := (LocalTrees.produce_steps computed).sprout
  refine ⟨tree.sproutReady, ?_, by rw [LocalState.Produced.sprout, opened]; rfl⟩
  simp [MixedBlockValidation.prepareSprout, pure, Except.mapError]

private theorem ownedSignature {providers scope proof signed deployment}
    (source : BranchProbe.WorkerAuthorization.SignatureSource providers scope proof signed)
    (mode : providers.joinSplitSignatures = some (.standalone deployment))
    (schedule : BranchProbe.externalJobs providers.state (providers.receiptMode.jobs scope) =
      (historicalCoveredPlan scope).residualJobs) :
    MixedBlockValidation.localSignatureReceipts (.standalone deployment) scope proof
      (historicalCoveredPlan scope).residualJobs = .ok signed := by
  cases source with
  | native off _ => simp [off] at mode
  | selectedLocal on planned bound =>
    cases Option.some.inj (on.symm.trans mode)
    rw [← schedule]
    exact bound.complete planned

/-- All-local finalize has an empty physical receipt envelope; the
authorization and tree rows are produced from the original candidate. -/
def emptyFinalize : Lean.Json := Lean.Json.mkObj [
  ("schemaVersion", Lean.toJson Protocol.workerSchemaVersion),
  ("command", .str "finalize"), ("receipts", .arr #[])]

private theorem emptyFinalize_decoded (deployment) :
    JoinSplitSignatures.decodeJson (some (.standalone deployment)) emptyFinalize = .ok [] := by
  rfl

/-- The selected sequential input preserves the original byte cursor and
receipt time. Job allocation and observation start time remain operational. -/
def coveredFrame (input : Input) (job started : Nat) : CoveredLocalFrame :=
  ⟨⟨input.raw, 0, input.raw.size⟩, input.receivedAt, started, job, emptyFinalize⟩

private theorem admissionAt {check keys deployment proofKeys prepared trace rec cell scope token residual packet}
    {frame : CoveredLocalFrame}
    (frameEq : frame.finalize = emptyFinalize)
    (ready : (localFrame frame (.local deployment) proofKeys prepared rec trace cell).preparation = .ok scope)
    (authorized : Ironwood.preauthorize check .fullLocal scope = .ok token)
    (jobs : frame.receiptJobs (.local deployment) proofKeys scope = [])
    (rows : frame.normalizedRows (.local deployment) proofKeys scope [] residual)
    (collected : StateOperations.collect (historicalCoveredPlan scope) residual = .ok packet) :
    coveredAdmission check (localFrame frame (.local deployment) proofKeys prepared rec trace cell) keys =
      .ok ⟨⟨scope, packet.produced.sprout, (historicalCoveredPlan scope).jobs, packet.receipts⟩, token, some packet⟩ := by
  have decoded := emptyFinalize_decoded deployment
  change (HistoryWire.configured (.local deployment) proofKeys frame.finalize).jobs
    (historicalCoveredPlan scope).residualJobs = [] at jobs
  change (HistoryWire.configured (.local deployment) proofKeys frame.finalize).rows scope
    (historicalCoveredPlan scope).residualJobs [] = .ok residual at rows
  unfold coveredAdmission
  have scheduled : scheduleHistory (coveredRoute check (localFrame frame (.local deployment) proofKeys prepared rec trace cell)
      keys) coveredMode (localFrame frame (.local deployment) proofKeys prepared rec trace cell).preparation =
      .ok ⟨scope, token, (historicalCoveredPlan scope).residualJobs⟩ := by
    simp [scheduleHistory, ready, coveredRoute, MixedBlockProbe.preauthorize, useLocal, authorized,
      bind, pure, Except.bind, Except.pure, Except.mapError]
    rfl
  change admitCoveredHistory (HistoryWire.configured (.local deployment) proofKeys frame.finalize) coveredMode _
    (JoinSplitSignatures.decodeJson (some (.standalone deployment)) frame.finalize) = _
  rw [scheduled, frameEq, decoded] at ⊢
  rw [frameEq] at jobs rows
  simp only [admitCoveredHistory, bind, Except.bind, Except.mapError, jobs, checkResidualJobs, admitHistory,
    prepareHistorySprout, rows, pure, Except.pure]
  change ((StateOperations.collect (historicalCoveredPlan scope) residual).mapError _).bind _ = _
  rw [collected]
  rfl

set_option maxHeartbeats 1500000 in
private theorem installedAt {check keys deployment proofKeys rec trace s}
    {before : State} {frame : CoveredLocalFrame} {scope : MixedBlockValidation.Prepared}
    {token : Preauthorized check .fullLocal scope}
    {packet : LocalState.Materialized (historicalCoveredPlan scope)} {out : Finished check} {cell : Readback}
    (host : Host) (alive : host.ready rec cell s)
    (admission : coveredAdmission check
      (localFrame frame (.local deployment) proofKeys (.ok scope) rec trace cell.ref) keys =
      .ok ⟨⟨scope, packet.produced.sprout, (historicalCoveredPlan scope).jobs, packet.receipts⟩, token, some packet⟩)
    (prep : MixedBlockValidation.prepare Sha256.hash Blake2b256.hash before frame.cursor frame.receivedAt = .ok scope)
    (chosen : Ironwood.finishLocalProofsM (m := Id) check .fullLocal (some keys)
      ConcreteBlake.exchange ConcreteBlake.historyExchange ConcreteSinsemilla.exchange ConcretePedersen.exchange
      frame.job frame.job scope packet.receipts packet.produced.sprout = .ok out)
    (pureReady : Ironwood.finishLocalProofs check .fullLocal (some keys) Blake2b256.hash Sinsemilla.tree
      Pedersen.Protocol.tree scope packet.receipts packet.produced.sprout = .ok out)
    (sprout : ∃ ready, MixedBlockValidation.prepareSprout scope = .ok ready ∧ packet.produced.sprout = some ready)
    (exactRows : out.result.receipts = packet.receipts)
    (scripts : ScriptLocal.combined.check packet.receipts = true)
    (signed : MixedBlockValidation.localSignatureReceipts (.standalone deployment) scope
      (JoinSplitSignatures.replayReceipts (.standalone deployment) packet.receipts)
      (historicalCoveredPlan scope).jobs = .ok packet.receipts) :
    ∃ step t, localStep check keys (.local deployment) before
      (localFrame frame (.local deployment) proofKeys (.ok scope) rec trace cell.ref) s = .ok step t ∧
        step.finished = some out ∧ step.installed = out.result.after ∧ host.live t := by
  obtain ⟨u, write, alive⟩ := host.write keys out rec cell s alive
  obtain ⟨elapsed, v, clock, alive⟩ := host.clock rec cell u alive
  obtain ⟨w, read, alive⟩ := host.read rec cell v alive
  obtain ⟨total, t, stop, alive⟩ := host.clock rec cell w alive
  obtain ⟨ready, sproutAt, sproutEq⟩ := sprout
  let a : Admission := ⟨scope, packet.produced.sprout, (historicalCoveredPlan scope).jobs, packet.receipts⟩
  let route : LocalRoute := some (useLocal check .fullLocal (some keys), cell.ref)
  let entry : HistoryAdmission route coveredMode := ⟨a, token, some packet⟩
  have finish : (finishCovered frame.job entry).run s = .ok (.ok out) u := by
    have ran := stagedAt (scope := scope) (token := token) chosen write
    unfold finishCovered
    simp only [entry, route, a, ExceptT.run_bind, bindIO, ran, EST.bind, liftRefusal, Except.mapError]
    rfl
  rw [← exactRows, sproutEq] at pureReady
  obtain ⟨observation, replay⟩ := replayAt (a := a) (trace := trace) read prep sproutAt pureReady
  have signature : configuredReplayAction (.local deployment) (.ok a) (.ok out.result) v = .ok none v :=
    signatureReplayAt (exactRows.symm ▸ scripts) (exactRows.symm ▸ signed)
  let result : HistoricalResult check .fullLocal (some keys) :=
    ⟨.ok out, some out, some observation, out.result.after, elapsed - frame.started, some (total - frame.started)⟩
  refine ⟨result, t, ?_, rfl, rfl, host.retire rec cell t alive⟩
  unfold localStep configuredHistoryStep
  change coveredHistoryStep before frame.cursor frame.receivedAt frame.started frame.job
    (ReplayInputs.configured (some rec) trace) _ _ s = _
  rw [admission]
  change checkedHistoryStep (some (useLocal check .fullLocal (some keys))) before frame.cursor frame.receivedAt
    frame.started (ReplayInputs.configured (some rec) trace) (.ok a) (finishCovered frame.job entry)
    (configuredReplayAction (.local deployment) (.ok a)) s = _
  have usingSha : (ReplayInputs.configured (some rec) trace).localSha = true := rfl
  have finished : (FinishedBy.accepted (route := some (useLocal check .fullLocal (some keys))) out) =
      out.result := rfl
  simp only [checkedHistoryStep, Except.map, EST.bind, finish, bindIO, clock, usingSha, ↓reduceIte,
    finished, signature, completeTimed, replay, stop, MixedBlockValidation.publishState, ioPure]
  rfl

/-- Internal bridge for the shared retained-source realization. The public
source theorem derives the plan, rather than asking callers to construct it. -/
theorem fromPlan {p : Interpreters} {check deployment providers keys proofKeys before input child s job started}
    (selection : LocalSelection check (.local deployment) providers)
    (sapling : providers.localSapling = some keys)
    (proofs : providers.proofRoute = (JoinSplitProofs.CoveredKeys.route
      (config := .local deployment) proofKeys))
    (plan : BranchProbe.WorkerAttempt.LocalPlan p providers false false before ⟨input, []⟩ child)
    (sha : p.sha = Sha256.hash) (blake : p.blake = Blake2b256.hash)
    (note : p.sinsemilla = Sinsemilla.tree) (pedersen : p.pedersen = Pedersen.Protocol.tree)
    (scriptProfile : providers.script = ScriptLocal.combined)
    (room : job < HistoryStaged.jobBound)
    (host : Host) (live : host.live s) :
    ∃ step out t, historicalCoveredLocalStep check keys (.local deployment) proofKeys
      before (coveredFrame input job started) s = .ok step t ∧
        step.finished = some out ∧ step.installed = child ∧ out.result.after = child ∧ host.live t := by
  have checkEq := selection.checkAction
  subst check
  let actual := ExecutionConfig.local deployment
  let frame := coveredFrame input job started
  have verdict : providers.state.verdicts = true := by rw [selection.state]; rfl
  have enabled : providers.state.enabled = true := by rw [selection.state]; rfl
  have planEq : (⟨providers.state, providers.receiptMode, plan.scope⟩ : LocalState.Plan) =
      historicalCoveredPlan plan.scope := by rw [selection.state, selection.receiptMode]; rfl
  have schedule : BranchProbe.externalJobs providers.state (providers.receiptMode.jobs plan.scope) =
      (historicalCoveredPlan plan.scope).residualJobs := by rw [selection.state, selection.receiptMode]; rfl
  have prep : MixedBlockValidation.prepare Sha256.hash Blake2b256.hash before frame.cursor frame.receivedAt =
      .ok plan.scope := by simpa only [sha, blake, frame, coveredFrame] using plan.prepared
  have preparedBlock := MixedBlockValidation.prepare_success_preparation _ _ before frame.cursor
    frame.receivedAt plan.scope prep
  have wire : frame.receiptJobs actual proofKeys plan.scope = [] := historicalCoveredLocal_wire preparedBlock
  have proofRows := plan.proofSchedule.complete
  change providers.proofRoute.normalize _ _ [] = .ok plan.proofRows at proofRows
  rw [schedule, selection.signatures, proofs] at proofRows
  have signMode : providers.joinSplitSignatures = some (.standalone deployment) := selection.signatures
  have signed := ownedSignature plan.signatureSchedule signMode schedule
  have normalized : frame.normalizedRows actual proofKeys plan.scope [] plan.signedRows := by
    change (do
      let rs ← (proofKeys.route.normalize plan.scope
        (JoinSplitSignatures.wireJobs (some (ExecutionConfig.local deployment).signatureMode)
          (historicalCoveredPlan plan.scope).residualJobs) []).mapError
            (validationFailure ∘ MixedBlockValidation.Error.joinSplitInputs)
      (MixedBlockValidation.localSignatureReceipts (.standalone deployment) plan.scope rs
        (historicalCoveredPlan plan.scope).residualJobs).mapError validationFailure) = .ok plan.signedRows
    simp only [proofRows, signed, bind, Except.bind, Except.mapError]
  obtain ⟨produced, packet, producedAt, materialized, sameRows⟩ := statePacket plan.stateSchedule enabled
  have captured := plan.captureSchedule.owned_eq verdict
  rw [captured] at materialized
  have signatureFull := signatureReplay plan.signatureSchedule signMode (p := p) blake
    producedAt materialized (sameRows.symm ▸ plan.completion)
  obtain ⟨value, assembled, made, woven, rowsEq, originalSigned⟩ :
      ∃ (value : LocalState.Produced (historicalCoveredPlan plan.scope))
        (packet : LocalState.Materialized (historicalCoveredPlan plan.scope)),
        (historicalCoveredPlan plan.scope).produce = .ok value ∧
        (historicalCoveredPlan plan.scope).materialize value plan.signedRows = .ok packet ∧
        packet.receipts = plan.finishedRows ∧ MixedBlockValidation.localSignatureReceipts (.standalone deployment)
          plan.scope (JoinSplitSignatures.replayReceipts (.standalone deployment) packet.receipts)
          (historicalCoveredPlan plan.scope).jobs = .ok packet.receipts := by
    rw [← planEq]
    exact ⟨produced, packet, producedAt, materialized, sameRows, signatureFull⟩
  obtain ⟨ready, sproutAt, localSprout⟩ := producedSprout made
  have scopedSprout : plan.sprout = some ready := by
    have attemptSprout := plan.sprouted
    rw [selection.sprout] at attemptSprout
    exact (Except.ok.inj (show (.ok (some ready) : Except MixedBlockValidation.Error _) = .ok plan.sprout
      from by simpa [sproutAt, Functor.map, Except.map] using attemptSprout)).symm
  have packetSprout : assembled.produced.sprout = some ready :=
    congrArg LocalState.Produced.sprout (LocalState.Plan.materialize_source woven).1 |>.trans localSprout
  have selectedEra : actual.supportsEra plan.scope.prepared.era = true := by
    have admitted := plan.era
    change (ExecutionConfig.local deployment).supportsEra plan.scope.prepared.era = true
    cases er : (ExecutionConfig.local deployment).supportsEra plan.scope.prepared.era <;>
      simp [Providers.checkEra, selection.selected, er, throw, throwThe] at admitted ⊢
  have computed : prepareLocal frame.job before frame.cursor frame.receivedAt s = .ok (.ok plan.scope) s :=
    exactPreparation prep plan.rawSize job s
  have collected : StateOperations.collect (historicalCoveredPlan plan.scope) plan.signedRows = .ok assembled := by
    simp [StateOperations.collect, made, woven, bind, Except.bind]
  obtain ⟨token, authorized⟩ : ∃ token, Ironwood.preauthorize providers.checkAction .fullLocal plan.scope = .ok token := by
    let Auth (mode : ProofMode) := ∃ token, Ironwood.preauthorize providers.checkAction mode plan.scope = .ok token
    have auth : Auth providers.actionMode := plan.localAuthorization.preauthorize
    exact selection.action ▸ auth
  have treeJob : job < 2 ^ 64 := room
  have noteJob : job < NoteTree.Wire.jobBound := treeJob
  have semantic := plan.completion
  rw [← rowsEq, scopedSprout, ← packetSprout] at semantic
  let ideal := Ironwood.finishLocalProofsM (m := Id) providers.checkAction .fullLocal (some keys)
    (Blake2b256.Batch.ideal Blake2b256.hash) (BranchStagedIO.historyExchange Blake2b256.hash)
    (NoteTreeStaged.idealExchange Sinsemilla.tree) (SaplingTreeStaged.idealExchange Pedersen.Protocol.tree)
    job job plan.scope assembled.receipts assembled.produced.sprout
  obtain ⟨out, chosen, outEq⟩ : ∃ out, ideal = .ok out ∧ out.result = plan.result := by
    have chosen := semantic.localModel_success plan.localAuthorization room noteJob
    simpa only [ideal, BranchProbe.WorkerCompletion.localModel, selection.action, sapling,
      blake, note, pedersen] using chosen
  have pureEq : Ironwood.finishLocalProofs providers.checkAction .fullLocal (some keys) Blake2b256.hash Sinsemilla.tree
      Pedersen.Protocol.tree plan.scope assembled.receipts assembled.produced.sprout = ideal := by
    have direct := semantic.directLocal_eq_model room treeJob
    simpa only [ideal, BranchProbe.WorkerCompletion.localModel, selection.action, sapling,
      blake, note, pedersen] using direct
  have pureReady := pureEq.trans chosen
  have chosen' : Ironwood.finishLocalProofsM (m := Id) providers.checkAction .fullLocal (some keys)
      ConcreteBlake.exchange ConcreteBlake.historyExchange ConcreteSinsemilla.exchange ConcretePedersen.exchange
      job job plan.scope assembled.receipts assembled.produced.sprout = .ok out := by
    have noteEq : ConcreteSinsemilla.exchange = NoteTreeStaged.idealExchange Sinsemilla.tree := by
      funext req; rw [ConcreteSinsemilla.exchange_eq]; rfl
    rw [noteEq, ConcretePedersen.exchange_eq]
    exact chosen
  have outRows : out.result.receipts = assembled.receipts := outEq.symm ▸ semantic.receipts_eq
  have scripts : ScriptLocal.combined.check assembled.receipts = true :=
    rowsEq.symm ▸ (scriptProfile ▸ plan.scriptCheck verdict)
  obtain ⟨rec, u, trace, v, cell, w, newRec, newTrace, newCell, alive⟩ := host.allocate s live
  have guard : (localFrame frame actual proofKeys (.ok plan.scope) rec trace cell.ref).preparation = .ok plan.scope := by
    change guardPreparation (some actual) ((Except.ok plan.scope : Except MixedBlockValidation.Error _).mapError
      validationFailure) = _
    simp [guardPreparation, Except.mapError, selectedEra, bind, Except.bind, pure, Except.pure]
  have entry := admissionAt (check := providers.checkAction) (keys := keys) rfl guard authorized wire normalized collected
  obtain ⟨step, t, ran, accepted, installed, alive⟩ := installedAt host alive entry prep chosen' pureReady
    ⟨ready, sproutAt, packetSprout⟩ outRows scripts originalSigned
  have readback := readbackAllocated newCell
  have full : historicalCoveredLocalStep providers.checkAction keys actual proofKeys before frame s = .ok step t := by
    unfold historicalCoveredLocalStep
    simp only [bindIO, EST.bind, computed, makeRecorder newRec, liftBase newTrace, readback]
    exact ran
  have after : out.result.after = child := (congrArg MixedBlockValidation.Accepted.after outEq).trans plan.after_eq
  exact ⟨step, out, t, full, accepted, installed.trans after, after, alive⟩
end Zcash.Runtime.Historical.RedJubjub.LocalCompleteness
