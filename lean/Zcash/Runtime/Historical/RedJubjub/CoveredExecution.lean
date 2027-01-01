module

public import Zcash.Runtime.Historical.RedJubjub.CoveredPublication
public import Zcash.Runtime.Historical.MixedBlockProbe
public import Zcash.Runtime.Historical.ExecutionConfig
public import Zcash.Runtime.Historical.WorkerPreparationResources
import Zcash.Runtime.Historical.WorkerInventory
import all Zcash.Runtime.Historical.BranchRuntime
import all Zcash.Runtime.Historical.JoinSplitProofs
import all Zcash.Runtime.Historical.JoinSplitSignatures
public import Zcash.Runtime.Historical.BranchStateIO
public import Zcash.Primitives.Sha256.Batch.Local
import all Zcash.Runtime.Historical.MixedBlockProbe
import all Zcash.Runtime.Historical.RedJubjub.CoveredPublication
import all Zcash.Runtime.Historical.RedJubjub.StagedPublication
import all Init.System.ST

public section

namespace Zcash.Runtime.Historical.MixedBlockProbe

open Zcash.Validation.Historical Zcash.Primitives
open BranchProbe (Returned preparation_resources)

private theorem prepareLocal_run {job state cursor receivedAt scope}
    (ran : Returned (prepareLocal job state cursor receivedAt) (.ok scope)) :
    MixedBlockValidation.prepareExactM (m := Id) Sha256.Batch.localExchange ConcreteBlake.exchange
      job state cursor receivedAt = .ok scope := by
  obtain ⟨s, t, ran⟩ := ran
  let prepared := MixedBlockValidation.prepareExactM (m := Id) Sha256.Batch.localExchange ConcreteBlake.exchange
    job state cursor receivedAt
  have reduced : prepareLocal job state cursor receivedAt s = .ok prepared s := rfl
  rw [reduced] at ran
  exact (EST.Out.ok.inj ran).1

/-- Read the original block and checked resource domain from the concrete
sequential preparation return. No foreign reply, observer law or preparation
certificate is supplied by the caller. -/
theorem prepareLocal_returned {job state cursor receivedAt scope}
    (ran : Returned (prepareLocal job state cursor receivedAt) (.ok scope)) :
    MixedBlockValidation.PreparedSource Sha256.hash Blake2b256.hash state cursor receivedAt scope ∧
      prepareBlock state scope.commitments.projection.block receivedAt = .ok scope.prepared := by
  have ready := prepareLocal_run (job := job) (state := state) (cursor := cursor)
    (receivedAt := receivedAt) (scope := scope) ran
  obtain ⟨plan, planned, count, bound⟩ := preparation_resources
    (sha := Sha256.Batch.localExchange) (blake := ConcreteBlake.exchange) (j := job)
    (before := state) (cursor := cursor) (time := receivedAt) (scope := scope)
    (fun _ checked => MixedBlockCommitments.Staged.preflight_resources checked) ready
  exact ⟨MixedBlockValidation.prepareExactM_success_source Sha256.hash Blake2b256.hash
    Sha256.Batch.localExchange ConcreteBlake.exchange (Sha256.Batch.ideal_truthful Sha256.hash)
    (Blake2b256.Batch.ideal_truthful Blake2b256.hash) job state (plan := plan) planned count bound receivedAt scope ready,
    MixedBlockValidation.prepareExactM_success_preparation
      (shaExchange := Sha256.Batch.localExchange) (blakeExchange := ConcreteBlake.exchange)
      (job := job) (state := state) (cursor := cursor) (receivedAt := receivedAt) (scope := scope) ready⟩

end Zcash.Runtime.Historical.MixedBlockProbe

namespace Zcash.Runtime.Historical.RedJubjub

open Zcash.Validation.Historical Zcash.Validation.Historical.Ironwood Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Primitives.Pedersen.Protocol (tree)
open BranchProbe (Returned returned_bind)
open MixedBlockProbe

/-- Original input to the configured sequential worker. Owner selections,
preparation, replay interpretations and authorization evidence are not inputs. -/
structure CoveredLocalFrame where
  cursor : Zcash.Encoding.Fields.Cursor
  receivedAt : Nat
  started : Nat
  job : Nat
  finalize : Lean.Json

def CoveredLocalFrame.original (frame : CoveredLocalFrame) (raw : ByteArray) : Prop :=
  frame.cursor = ⟨raw, 0, raw.size⟩

abbrev CoveredLocalFrame.time (frame : CoveredLocalFrame) : Nat := frame.receivedAt

def CoveredLocalFrame.wireRows (frame : CoveredLocalFrame) (config : ExecutionConfig)
    (wire : List Receipt) : Prop :=
  JoinSplitSignatures.decodeJson (some config.signatureMode) frame.finalize = .ok wire

def CoveredLocalFrame.receiptJobs (frame : CoveredLocalFrame) (config : ExecutionConfig)
    (keys : JoinSplitProofs.CoveredKeys config) (scope : MixedBlockValidation.Prepared) : List Job :=
  (HistoryWire.configured config keys frame.finalize).jobs (historicalCoveredPlan scope).residualJobs

/-- External consensus-verdict inventory, in original occurrence order. -/
def coveredLocalInventory (config : ExecutionConfig) (scope : MixedBlockValidation.Prepared) : List Job :=
  match config with
  | .local _ => []
  | .hybrid _ => scope.prepared.jobs.filter (fun job => job.kind == .phgr)

def CoveredLocalFrame.normalizedRows (frame : CoveredLocalFrame) (config : ExecutionConfig)
    (keys : JoinSplitProofs.CoveredKeys config) (scope : MixedBlockValidation.Prepared)
    (wire residual : List Receipt) : Prop :=
  (HistoryWire.configured config keys frame.finalize).rows scope (historicalCoveredPlan scope).residualJobs wire =
    .ok residual

private def localFrame (frame : CoveredLocalFrame) (config : ExecutionConfig)
    (keys : JoinSplitProofs.CoveredKeys config)
    (prepared : Except MixedBlockValidation.Error MixedBlockValidation.Prepared)
    (recorder : SaplingTreePureReplay.Recorder) (trace : IO.Ref (List Lean.Json))
    (readback : IO.Ref AuthorizationReadback) : CoveredFrame :=
  ⟨frame.cursor, frame.receivedAt, frame.started, frame.job,
    HistoryWire.configured config keys frame.finalize,
    guardPreparation (some config) (prepared.mapError validationFailure),
    ReplayInputs.configured (some recorder) trace, readback⟩

private def localStep (check : Zcash.Primitives.Ironwood.Input → Ironwood.LocalAuthorization.Verdict)
    (keys : SaplingGroth16.Keys) (config : ExecutionConfig) (before : State) (frame : CoveredFrame) :
    IO (HistoricalResult check .fullLocal (some keys)) :=
  configuredHistoryStep config before frame.cursor frame.receivedAt frame.started frame.job
    frame.inputs.recorder frame.inputs.trace (coveredAdmission check frame keys)

/-- The production sequential stage with the selected local digest, signature,
proof and replay owners. No external reply supplies preparation or replay. -/
noncomputable def historicalCoveredLocalStep
    (check : Zcash.Primitives.Ironwood.Input → Ironwood.LocalAuthorization.Verdict) (keys : SaplingGroth16.Keys)
    (config : ExecutionConfig) (proofKeys : JoinSplitProofs.CoveredKeys config)
    (before : State) (frame : CoveredLocalFrame) : IO (HistoricalResult check .fullLocal (some keys)) := do
  let prepared ← prepareLocal frame.job before frame.cursor frame.receivedAt
  let recorder ← SaplingTreePureReplay.create
  let trace ← IO.mkRef []
  let readback ← IO.mkRef ({} : AuthorizationReadback)
  localStep check keys config before (localFrame frame config proofKeys prepared recorder trace readback)

private theorem localStep_returned {check keys config proofKeys before frame step}
    (ran : Returned (historicalCoveredLocalStep check keys config proofKeys before frame) step) :
    ∃ prepared recorder trace readback,
      Returned (prepareLocal frame.job before frame.cursor frame.receivedAt) prepared ∧
      Returned (localStep check keys config before (localFrame frame config proofKeys prepared recorder trace readback))
        step := by
  obtain ⟨s, t, ran⟩ := ran
  unfold historicalCoveredLocalStep at ran
  obtain ⟨prepared, u, computed, ran⟩ := returned_bind ran
  obtain ⟨recorder, v, _, ran⟩ := returned_bind ran
  obtain ⟨trace, w, _, ran⟩ := returned_bind ran
  obtain ⟨readback, x, _, ran⟩ := returned_bind ran
  exact ⟨prepared, recorder, trace, readback, ⟨s, u, computed⟩, ⟨x, t, ran⟩⟩

private theorem localFrame_prepared {frame : CoveredLocalFrame} {config proofKeys before prepared recorder trace readback}
    (computed : Returned (prepareLocal frame.job before frame.cursor frame.receivedAt) prepared)
    {scope} (admitted : (localFrame frame config proofKeys prepared recorder trace readback).preparation = .ok scope) :
    (MixedBlockValidation.PreparedSource Sha256.hash Blake2b256.hash before frame.cursor frame.receivedAt scope ∧
      prepareBlock before scope.commitments.projection.block frame.receivedAt = .ok scope.prepared) ∧
      config.supportsEra scope.prepared.era = true := by
  change guardPreparation (some config) (prepared.mapError validationFailure) = .ok scope at admitted
  cases prepared with
  | error err => simp [guardPreparation, Except.mapError, bind, Except.bind] at admitted
  | ok prepared =>
    simp only [guardPreparation, Except.mapError, bind, Except.bind, Option.any_some] at admitted
    split at admitted
    · contradiction
    · rename_i supported
      cases (Except.ok.inj admitted)
      exact ⟨prepareLocal_returned computed, by simpa using supported⟩

/-- The exact external schedule, in the order of the original prepared jobs. -/
theorem historicalCoveredLocal_wire {frame : CoveredLocalFrame} {config proofKeys scope before receivedAt}
    (ready : prepareBlock before scope.commitments.projection.block receivedAt = .ok scope.prepared) :
    frame.receiptJobs config proofKeys scope = coveredLocalInventory config scope := by
  have residual : (historicalCoveredPlan scope).residualJobs =
      BranchProbe.externalJobs AuthorizationMode.covered.state
        ((MixedBlockValidation.ReceiptMode.actionFull true).jobs scope) := by
    simp only [BranchProbe.externalJobs, show AuthorizationMode.covered.state.enabled = true from rfl, ↓reduceIte]
    rfl
  unfold CoveredLocalFrame.receiptJobs HistoryWire.jobs
  rw [residual]
  change proofKeys.route.wireJobs (JoinSplitSignatures.wireJobs (some config.signatureMode)
    (BranchProbe.externalJobs AuthorizationMode.covered.state
      ((MixedBlockValidation.ReceiptMode.actionFull true).jobs scope))) = _
  cases config with
  | «local» deployment =>
    apply JoinSplitPlan.ProofRoute.wireJobs_eq_nil_iff.mpr
    intro job member
    rcases BranchProbe.WorkerInventory.residualProofKinds ready deployment job member with kind | kind <;>
      simp [JoinSplitPlan.ProofRoute.owner, JoinSplitProofs.CoveredKeys.route, kind,
        JoinSplitPlan.PhgrRoute.mode, JoinSplitPlan.Groth16Route.mode]
  | hybrid deployment =>
    have phgr : (JoinSplitProofs.CoveredKeys.route proofKeys).phgr.mode ≠ .standalone := by
      change JoinSplitPlan.Groth16Mode.native ≠ .standalone
      decide
    simp only [ExecutionConfig.signatureMode, ExecutionConfig.deployment]
    rw [JoinSplitPlan.ProofRoute.wireJobs_hybrid rfl phgr
      (BranchProbe.WorkerInventory.residualProofKinds ready deployment)]
    simp only [JoinSplitSignatures.wireJobs, BranchProbe.externalJobs,
      AuthorizationMode.covered, LocalState.Mode.enabled, Bool.true_or, ↓reduceIte,
      MixedBlockValidation.ReceiptMode.jobs_actionFull, coveredLocalInventory, List.filter_filter]
    apply List.filter_congr
    intro job _
    have phgrSlot : (job.kind == .phgr) = decide (job.kind = .phgr) := by cases job.kind <;> rfl
    by_cases kind : job.kind = .phgr
    · simp [kind, MixedBlockValidation.coveredActionJob, LocalState.Mode.external, LocalState.Mode.owner]
      decide
    · simp [phgrSlot, kind]

private theorem localSignatureNormalization {frame : CoveredLocalFrame} {config proofKeys scope wire residual}
    (normalized : frame.normalizedRows config proofKeys scope wire residual) :
    ∃ proofRows, MixedBlockValidation.localSignatureReceipts config.signatureMode scope proofRows
      (historicalCoveredPlan scope).residualJobs = .ok residual := by
  let jobs := (historicalCoveredPlan scope).residualJobs
  change ((HistoryWire.configured config proofKeys frame.finalize).rows scope jobs wire) = .ok residual at normalized
  unfold HistoryWire.rows at normalized
  change (do
    let rows ← (proofKeys.route.normalize scope (JoinSplitSignatures.wireJobs (some config.signatureMode) jobs) wire).mapError
      (validationFailure ∘ MixedBlockValidation.Error.joinSplitInputs)
    (MixedBlockValidation.localSignatureReceipts config.signatureMode scope rows jobs).mapError validationFailure) =
    .ok residual at normalized
  cases h : proofKeys.route.normalize scope (JoinSplitSignatures.wireJobs (some config.signatureMode) jobs) wire with
  | error err => simp [h, bind, Except.bind, Except.mapError] at normalized
  | ok rows =>
    refine ⟨rows, ?_⟩
    cases checked : MixedBlockValidation.localSignatureReceipts config.signatureMode scope rows jobs with
    | error err => simp [h, checked, bind, Except.bind, Except.mapError] at normalized
    | ok result => simpa [h, checked, bind, Except.bind, Except.mapError] using normalized

/-- The raw input's actual normalized packet and its local signature
authorization are attached to the installed result. Only the hybrid profile
has external consensus receipts, exactly the ordered PHGR occurrences. -/
theorem historicalCoveredLocal_published {check keys config proofKeys before frame step out raw}
    (ran : Returned (historicalCoveredLocalStep check keys config proofKeys before frame) step)
    (success : step.finished = some out) (original : frame.original raw) :
    step.installed = out.result.after ∧
      (∃ direct, step.replay = some direct ∧ HistoricalReplayAgrees out.result direct.result) ∧
      out.Completed .fullLocal (some keys) Sha256.hash Blake2b256.hash Sinsemilla.tree tree
        before ⟨raw, 0, raw.size⟩ frame.time ∧
      config.supportsEra out.result.prepared.era = true ∧
      MixedBlockValidation.LocalJoinSplitAuthorization config.deployment Blake2b256.hash out.result ∧
      let scope := out.result.checked.scope
      let plan := historicalCoveredPlan scope
      ∃ (wire residual : List Receipt) (packet : LocalState.Materialized plan),
        frame.wireRows config wire ∧
        wire.map Receipt.job = coveredLocalInventory config scope ∧
        frame.normalizedRows config proofKeys scope wire residual ∧
        StateOperations.collect plan residual = .ok packet ∧ LocalState.Installed plan packet out.result := by
  obtain ⟨prepared, recorder, trace, readback, computed, staged⟩ := localStep_returned ran
  obtain ⟨published, replay, completed, scope, wire, residual, packet, decoded, listed, normalized, collected,
    installed, ready, admitted⟩ := covered_published staged success
      (fun _ entered => (localFrame_prepared computed entered).1)
  have era := (localFrame_prepared computed admitted).2
  have original : frame.cursor = ⟨raw, 0, raw.size⟩ := original
  change out.Completed .fullLocal (some keys) Sha256.hash Blake2b256.hash Sinsemilla.tree tree
    before frame.cursor frame.time at completed
  change wire.map Receipt.job = frame.receiptJobs config proofKeys scope at listed
  change frame.normalizedRows config proofKeys scope wire residual at normalized
  rw [historicalCoveredLocal_wire ready] at listed
  obtain ⟨_, signed⟩ := localSignatureNormalization normalized
  obtain ⟨_, woven⟩ := collected_woven collected
  have residualEq := (LocalState.Plan.materialize_source woven).2.1
  have authorized : MixedBlockValidation.LocalJoinSplitAuthorization config.deployment Blake2b256.hash out.result :=
    installed.localAuthorization_enriched signed (by rw [residualEq]; exact .refl _)
  refine ⟨published, replay, original ▸ completed, ?_, authorized, ?_⟩
  · simpa only [MixedBlockValidation.Accepted.prepared, installed.scope_eq, historicalCoveredPlan] using era
  · rw [installed.scope_eq]
    exact ⟨wire, residual, packet, decoded, listed, normalized, collected, installed⟩

/-- PHGR verification on the installed scope follows from selecting the
all-local profile. The original finalize input supplies no PHGR verdicts. -/
theorem historicalCoveredLocal_phgr {check keys deployment proofKeys before frame step out raw}
    (ran : Returned (historicalCoveredLocalStep check keys (.local deployment) proofKeys before frame) step)
    (success : step.finished = some out) (original : frame.original raw) :
    step.installed = out.result.after ∧
      MixedBlockValidation.PreparedSource Sha256.hash Blake2b256.hash before ⟨raw, 0, raw.size⟩ frame.time
        out.result.checked.scope ∧ JoinSplitPlan.PhgrVerified out.result.checked.scope := by
  obtain ⟨published, _, completed, _, _, wire, residual, packet, _, _, normalized, collected, installed⟩ :=
    historicalCoveredLocal_published ran success original
  let p := historicalCoveredPlan out.result.checked.scope
  change StateOperations.collect p residual = .ok packet at collected
  obtain ⟨_, woven⟩ := collected_woven collected
  have residualEq := (LocalState.Plan.materialize_source woven).2.1
  let wireOwner := HistoryWire.configured (.local deployment) proofKeys frame.finalize
  change wireOwner.rows p.scope p.residualJobs wire = .ok residual at normalized
  obtain ⟨_, proof, allOk⟩ := historyNormalization_proofs normalized
    (residualEq ▸ exactPositive installed.residual)
  have selected : wireOwner.proofRoute.phgr.mode ≠ .native := by
    change JoinSplitPlan.Groth16Mode.standalone ≠ .native
    decide
  exact ⟨published, completed.source.preparation, wireOwner.proofRoute.normalize_phgrVerified selected proof allOk⟩

/-- A refused frame never installs a partial local packet. -/
theorem historicalCoveredLocal_refused {check keys config proofKeys before frame step}
    (ran : Returned (historicalCoveredLocalStep check keys config proofKeys before frame) step)
    (refused : step.finished = none) : step.installed = before := by
  obtain ⟨_, _, _, _, _, staged⟩ := localStep_returned ran
  exact covered_refused staged refused

end Zcash.Runtime.Historical.RedJubjub
