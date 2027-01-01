module

public import Zcash.Runtime.Historical.RedJubjub.StagedPublication
import all Zcash.Runtime.Historical.RedJubjub.StagedPublication
import all Zcash.Runtime.Historical.RedJubjub.Gate
import all Zcash.Runtime.Historical.MixedBlockProbe
public import Zcash.Runtime.Historical.AuthorizationMode
public import Zcash.Runtime.Historical.LocalStateWire
public import Zcash.Runtime.Historical.StateOperations
public import Zcash.Validation.Historical.LocalHeaderGenesisProofs
public import Zcash.Validation.Historical.LocalOrchardInstallation
public import Zcash.Validation.Historical.LocalStateVerdicts

public section

namespace Zcash.Runtime.Historical.RedJubjub

open Zcash.Validation.Historical Zcash.Validation.Historical.Ironwood
open Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Runtime.Historical.BranchProbe (Returned)

open MixedBlockProbe
open Zcash.Primitives.Pedersen.Protocol (tree)

private abbrev coveredMode := Zcash.Runtime.Historical.AuthorizationMode.covered.state
private abbrev coveredReceipts := Ironwood.ProofMode.fullLocal.receiptMode true

/-- Receipt-free raw initialization uses the same original-header producer as
the runtime. -/
def historicalCoveredGenesis (profile : Zcash.Network.Historical.Profile) (raw : ByteArray) :
    Except (String × String) State :=
  (localGenesis profile raw).mapError (·.failure)

/-- Successful initialization certifies the configured genesis bytes. -/
theorem historicalCovered_genesis {profile raw state}
    (ran : historicalCoveredGenesis profile raw = .ok state) : LocalHeader.GenesisSource profile raw state := by
  cases initialized : LocalHeader.initializeGenesis profile raw with
  | error e => simp [historicalCoveredGenesis, localGenesis, initialized, Except.mapError] at ran
  | ok initial =>
    have same : initial = state := by
      simpa [historicalCoveredGenesis, localGenesis, initialized, Except.mapError] using ran
    exact same ▸ LocalHeader.initializeGenesis_sound initialized

private def coveredRoute (check : Zcash.Primitives.Ironwood.Input → Ironwood.LocalAuthorization.Verdict) (f : LiveFrame) (keys : SaplingGroth16.Keys) : LocalRoute :=
  some (useLocal check .fullLocal (some keys), f.readback)

private def coveredAdmission (check : Zcash.Primitives.Ironwood.Input → Ironwood.LocalAuthorization.Verdict) (f : LiveFrame) (keys : SaplingGroth16.Keys) :=
  admitCoveredHistory f.wire coveredMode (scheduleHistory (coveredRoute check f keys) coveredMode f.preparation)
    (Zcash.Runtime.Historical.JoinSplitSignatures.decodeJson f.wire.joinSplitSignatures f.wire.finalize)

/-- The selected checked-history step, independent of the retained branch
probe. The caller supplies the same bounded input, preparation and replay
observation record as the checked-history worker. -/
noncomputable def historicalCoveredStep
    (check : Zcash.Primitives.Ironwood.Input → Ironwood.LocalAuthorization.Verdict) (keys : SaplingGroth16.Keys) (before : State) (frame : HistoricalFrame) :
    IO (HistoricalResult check .fullLocal (some keys)) :=
  let f : LiveFrame := frame
  coveredHistoryStep before f.cursor f.receivedAt f.started f.job f.inputs
    (coveredAdmission check f keys) f.otherReplay

def historicalCoveredPlan (scope : MixedBlockValidation.Prepared) : LocalState.Plan :=
  ⟨coveredMode, coveredReceipts, scope⟩

noncomputable def HistoricalFrame.coveredReceiptJobs (frame : HistoricalFrame) (scope : MixedBlockValidation.Prepared) :
    List Job :=
  (show LiveFrame from frame).wire.jobs (historicalCoveredPlan scope).residualJobs

def HistoricalFrame.coveredWireRows (frame : HistoricalFrame) (wire : List Receipt) : Prop :=
  let f : LiveFrame := frame
  Zcash.Runtime.Historical.JoinSplitSignatures.decodeJson f.wire.joinSplitSignatures f.wire.finalize = .ok wire

def HistoricalFrame.coveredNormalizedRows (frame : HistoricalFrame) (scope : MixedBlockValidation.Prepared)
    (wire residual : List Receipt) : Prop :=
  (show LiveFrame from frame).wire.rows scope (historicalCoveredPlan scope).residualJobs wire = .ok residual

/-- The selected profile's externally visible schedule excludes each locally
owned verdict and Orchard recovery. The proof and signature projections
preserve the remaining jobs' order. -/
theorem historicalCovered_wire {frame : HistoricalFrame} {scope : MixedBlockValidation.Prepared} {job : Job}
    (listed : job ∈ frame.coveredReceiptJobs scope) :
    job.kind ≠ .header ∧ job.kind ≠ .scripts ∧ job.kind ≠ .historyAuthCommitment ∧
      job.kind ≠ .orchardCoinbaseRecovery := by
  let f : LiveFrame := frame
  let plan := historicalCoveredPlan scope
  have residual : job ∈ plan.wireJobs f.wire.joinSplitSignatures :=
    (f.wire.sproutGroth16.mode.wireJobs_sublist _).subset listed
  obtain ⟨header, scripts, commitment⟩ := LocalState.Plan.wire_no_verdicts (p := plan) rfl residual
  exact ⟨header, scripts, commitment, LocalState.Plan.wire_no_orchardRecovery (p := plan) rfl residual⟩

private theorem checkedResidual_sublist {jobs : List Job} {rows : List Receipt}
    (checked : checkResidualJobs jobs rows = .ok ()) : (rows.map Receipt.job).Sublist jobs := by
  induction jobs generalizing rows with
  | nil =>
    cases rows with
    | nil => exact List.Sublist.slnil
    | cons => cases checked
  | cons job jobs ih =>
    cases rows with
    | nil => cases checked
    | cons row rest =>
      by_cases same : job = row.job
      · subst job
        by_cases ok : row.ok = true
        · exact .cons₂ _ (ih (by simpa [checkResidualJobs, ok] using checked))
        · cases rest with
          | nil => exact .cons₂ _ (List.nil_sublist _)
          | cons => simp [checkResidualJobs, ok] at checked
      · simp [checkResidualJobs, same] at checked

private theorem coveredAdmission_packet {check f keys entry}
    (ready : coveredAdmission check f keys = .ok entry) :
    f.preparation = .ok entry.admitted.1 ∧
    ∃ (wire residual : List Receipt) (packet : LocalState.Materialized ⟨coveredMode, coveredReceipts, entry.admitted.1⟩),
      Zcash.Runtime.Historical.JoinSplitSignatures.decodeJson f.wire.joinSplitSignatures f.wire.finalize = .ok wire ∧
      (wire.map Receipt.job).Sublist (f.wire.jobs
        (⟨coveredMode, coveredReceipts, entry.admitted.1⟩ : LocalState.Plan).residualJobs) ∧
      f.wire.rows entry.admitted.1
        (⟨coveredMode, coveredReceipts, entry.admitted.1⟩ : LocalState.Plan).residualJobs wire = .ok residual ∧
      StateOperations.collect ⟨coveredMode, coveredReceipts, entry.admitted.1⟩ residual = .ok packet ∧
      entry.admitted.2.1 = packet.produced.sprout ∧ entry.admitted.2.2.2 = packet.receipts := by
  unfold coveredAdmission admitCoveredHistory at ready
  cases h : scheduleHistory (coveredRoute check f keys) coveredMode f.preparation with
  | error => simp [h, bind, Except.bind] at ready
  | ok scheduled =>
    rcases scheduled with ⟨scope, token, jobs⟩
    obtain ⟨prep, _, sameJobs⟩ := schedule_source h
    let plan : LocalState.Plan := ⟨coveredMode, coveredReceipts, scope⟩
    have schedule : jobs = plan.residualJobs := sameJobs
    have sprout : prepareHistorySprout true coveredMode scope = .ok none := rfl
    cases decoded : Zcash.Runtime.Historical.JoinSplitSignatures.decodeJson f.wire.joinSplitSignatures f.wire.finalize with
    | error err => simp [h, decoded, bind, Except.bind, Except.mapError] at ready
    | ok wire =>
      cases matchesJobs : checkResidualJobs (f.wire.jobs jobs) wire with
      | error err => simp [h, decoded, matchesJobs, bind, Except.bind, Except.mapError] at ready
      | ok _ =>
        simp only [h, decoded, matchesJobs, bind, Except.bind, Except.mapError, admitHistory,
          show coveredMode.enabled = true from rfl, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ready
        rw [sprout] at ready
        cases normalized : f.wire.rows scope jobs wire with
        | error err => simp [normalized] at ready
        | ok residual =>
          cases collected : StateOperations.collect plan residual with
          | error err =>
            simp [normalized, show StateOperations.collect ⟨coveredMode, historyReceiptMode (coveredRoute check f keys), scope⟩
              residual = .error err from collected] at ready
          | ok packet =>
            simp only [normalized, show StateOperations.collect ⟨coveredMode, historyReceiptMode (coveredRoute check f keys), scope⟩
              residual = .ok packet from collected, show coveredMode.trees = true from rfl, ↓reduceIte,
              pure, Except.pure] at ready
            cases Except.ok.inj ready
            refine ⟨prep, wire, residual, packet, rfl, ?_, schedule ▸ normalized, collected, rfl, rfl⟩
            rw [← schedule]
            exact checkedResidual_sublist (by simpa only [matchesJobs])

private abbrev coveredHash := Blake2b256.hash
private abbrev coveredNote := Zcash.Primitives.Sinsemilla.tree

private theorem coveredIdeal {check keys f job}
    {entry : HistoryAdmission (coveredRoute check f keys) coveredMode} {out : Finished check}
    (ran : Returns (finishCovered (route := coveredRoute check f keys) job entry) out) :
    Ironwood.finishLocalProofs check .fullLocal (some keys) coveredHash coveredNote tree
      entry.admitted.1 entry.admitted.2.2.2 entry.admitted.2.1 = .ok out := by
  unfold finishCovered at ran
  obtain ⟨result, stage, done⟩ := transportBind ran
  have complete := liftRefusal_return done
  cases result with
  | error error => cases complete
  | ok actual =>
    cases Except.ok.inj complete
    have staged := selectedLocal_returned stage
    have blake : BranchStagedIO.BlakeReplies coveredHash (failure := Refusal)
        (pure ∘ ConcreteBlake.exchange) := by
      intro req reply digest got checked
      cases transportPure got
      exact checked
    have history : BranchStagedIO.HistoryReplies coveredHash (failure := Refusal)
        (fun call req => pure (ConcreteBlake.historyExchange call req)) := by
      intro call request reply got
      exact transportPure got
    have note : BranchStagedIO.NoteReplies coveredNote (failure := Refusal)
        (pure ∘ ConcreteSinsemilla.exchange) := by
      intro q replies _ got _ r member echoed
      exact ConcreteSinsemilla.truthful q replies (transportPure got) r member echoed
    have sapling : BranchStagedIO.SaplingReplies tree (failure := Refusal)
        (pure ∘ ConcretePedersen.exchange) := by
      intro q replies _ got _ r member echoed
      exact ConcretePedersen.truthful q replies (transportPure got) r member echoed
    exact Ironwood.finishLocalProofsM_success_truthful (Blake2b256.Batch.ideal coveredHash)
      (Blake2b256.Batch.ideal_truthful _) (BranchStagedIO.historyExchange coveredHash) (historyTruth _)
      _ (noteTruth _) _ (treeTruth _)
      (BranchStagedIO.finishLocalProofs blake history note sapling _ _ _ job job _ _ _ _ staged)

/-- An actual checked-history publication has the exact original finalize
rows, typed local producers, and installed state. No covered result owes a
native meaning or any extra provider contract. The source premise is only
about the preparation (`SHA_BATCH` remains external). -/
theorem historicalCovered_published {check keys before frame step out sha raw}
    (ran : Returned (historicalCoveredStep check keys before frame) step)
    (success : step.finished = some out) (original : frame.original raw)
    (prepare : ∀ scope, frame.admits scope → frame.prepared sha Blake2b256.hash before scope) :
    step.installed = out.result.after ∧
      (∃ direct, step.replay = some direct ∧ HistoricalReplayAgrees out.result direct.result) ∧
      out.Completed .fullLocal (some keys) sha Blake2b256.hash Zcash.Primitives.Sinsemilla.tree tree
        before ⟨raw, 0, raw.size⟩ frame.time ∧
      ∃ (scope : MixedBlockValidation.Prepared),
        let plan := historicalCoveredPlan scope
        ∃ (wire residual : List Receipt) (packet : LocalState.Materialized plan),
          frame.coveredWireRows wire ∧ (wire.map Receipt.job).Sublist (frame.coveredReceiptJobs scope) ∧
          frame.coveredNormalizedRows scope wire residual ∧
          StateOperations.collect plan residual = .ok packet ∧ LocalState.Installed plan packet out.result := by
  let f : LiveFrame := frame
  have success := staged_ok success
  obtain ⟨published, entered, replayed⟩ := step_trace ran
  rw [success] at published entered
  cases admission : coveredAdmission check (show LiveFrame from frame) keys with
  | error e => simp [admission, StageReturned, Except.map] at entered
  | ok entry =>
    have ranStage : Returned (finishCovered (show LiveFrame from frame).job entry).run (.ok out) := by
      simp only [admission, Except.map, StageReturned] at entered
      exact entered
    have done := coveredIdeal ranStage
    have mapped : (coveredAdmission check (show LiveFrame from frame) keys).map HistoryAdmission.admitted =
        .ok entry.admitted := by simp [admission, Except.map]
    obtain ⟨direct, _, replayEq, replayRan⟩ :=
      replayed (useLocal check .fullLocal (some keys)) entry.admitted out rfl mapped success
    obtain ⟨prepared, originalRows, residual, packet, decoded, wireJobs, normalized, collected, sprout, rows⟩ :=
      coveredAdmission_packet admission
    obtain ⟨source, bound⟩ := prepare entry.admitted.1 prepared
    change f.cursor = ⟨raw, 0, raw.size⟩ at original
    rw [original] at source
    refine ⟨published, ⟨direct, replayEq, (replay_returned replayRan).1⟩,
      Ironwood.finishLocalProofs_completed source bound done,
      entry.admitted.1, originalRows, residual, packet, decoded, wireJobs, normalized, collected, ?_⟩
    let plan : LocalState.Plan := ⟨coveredMode, coveredReceipts, entry.admitted.1⟩
    change StateOperations.collect plan residual = .ok packet at collected
    have made : plan.produce = .ok packet.produced := by
      unfold StateOperations.collect at collected
      cases h : plan.produce with
      | error err => simp [h, bind, Except.bind] at collected
      | ok p =>
        have woven : plan.materialize p residual = .ok packet := by
          simpa only [h, bind, Except.bind] using collected
        exact congrArg Except.ok (LocalState.Plan.materialize_source woven).1.symm
    have woven : plan.materialize packet.produced residual = .ok packet := by
      simpa only [StateOperations.collect, made, bind, Except.bind] using collected
    exact LocalState.install_of_finish made woven (fun t found => by
      rw [sprout, LocalState.Produced.sprout, found]; rfl)
      (rows ▸ (Ironwood.finishLocalProofs_success done).1)

/-- The locally recovered V2 note is the witness used by the actual
installed funding and amount checks, not a separately recovered note. -/
theorem historicalCovered_orchard {check keys before frame step out sha raw index job}
    (ran : Returned (historicalCoveredStep check keys before frame) step)
    (success : step.finished = some out) (original : frame.original raw)
    (prepare : ∀ scope, frame.admits scope → frame.prepared sha Blake2b256.hash before scope)
    (atJob : (historicalCoveredPlan out.result.checked.scope).jobs[index]? = some job)
    (kind : job.kind = .orchardCoinbaseRecovery) :
    step.installed = out.result.after ∧ ∃ w, LocalState.OrchardInstallation out.result index job w := by
  obtain ⟨published, _, _, scope, _, _, _, _, _, _, _, installed⟩ :=
    historicalCovered_published ran success original prepare
  rw [installed.scope_eq] at atJob
  exact ⟨published, installed.orchardAt atJob (kind.symm ▸ (rfl :
    (historicalCoveredPlan scope).mode.owner .orchardCoinbaseRecovery = .orchardRecovery))⟩

/-- A returned refusal never installs a partial covered packet. -/
theorem historicalCovered_refused {check keys before frame step}
    (ran : Returned (historicalCoveredStep check keys before frame) step)
    (refused : step.finished = none) : step.installed = before := by
  have publish := (step_trace ran).1
  change (step : LiveResult check .fullLocal (some keys)).staged.toOption = none at refused
  cases stage : (step : LiveResult check .fullLocal (some keys)).staged with
  | error => simpa only [HistoricalResult.installed, stage, Except.map, MixedBlockValidation.publishState] using publish
  | ok => simp [stage, Except.toOption] at refused

end Zcash.Runtime.Historical.RedJubjub
