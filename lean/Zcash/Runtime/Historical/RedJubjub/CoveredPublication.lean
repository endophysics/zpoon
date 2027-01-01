module

public import Zcash.Runtime.Historical.RedJubjub.StagedPublication
import all Zcash.Runtime.Historical.RedJubjub.StagedPublication
import all Zcash.Runtime.Historical.RedJubjub.Gate
import all Zcash.Runtime.Historical.MixedBlockProbe
public import Zcash.Runtime.Historical.AuthorizationMode
public import Zcash.Runtime.Historical.LocalStateWire
import all Zcash.Runtime.Historical.LocalStateWire
import all Zcash.Validation.Historical.JoinSplitPlan.ProofSchedule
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

private structure CoveredFrame where
  cursor : Zcash.Encoding.Fields.Cursor
  receivedAt : Nat
  started : Nat
  job : Nat
  wire : HistoryWire
  preparation : Except Refusal MixedBlockValidation.Prepared
  inputs : ReplayInputs
  readback : IO.Ref AuthorizationReadback

private def LiveFrame.covered (f : LiveFrame) : CoveredFrame :=
  ⟨f.cursor, f.receivedAt, f.started, f.job, f.wire, f.preparation, f.inputs, f.readback⟩

private def coveredRoute (check : Zcash.Primitives.Ironwood.Input → Ironwood.LocalAuthorization.Verdict) (f : CoveredFrame) (keys : SaplingGroth16.Keys) : LocalRoute :=
  some (useLocal check .fullLocal (some keys), f.readback)

private def coveredAdmission (check : Zcash.Primitives.Ironwood.Input → Ironwood.LocalAuthorization.Verdict)
    (f : CoveredFrame) (keys : SaplingGroth16.Keys) :=
  admitCoveredHistory f.wire coveredMode (scheduleHistory (coveredRoute check f keys) coveredMode f.preparation)
    (Zcash.Runtime.Historical.JoinSplitSignatures.decodeJson f.wire.joinSplitSignatures f.wire.finalize)

private def coveredStep (check : Zcash.Primitives.Ironwood.Input → Ironwood.LocalAuthorization.Verdict)
    (keys : SaplingGroth16.Keys) (before : State) (f : CoveredFrame)
    (otherReplay : Except Refusal MixedBlockValidation.Accepted → IO (Option Lean.Json)) :
    IO (HistoricalResult check .fullLocal (some keys)) :=
  coveredHistoryStep before f.cursor f.receivedAt f.started f.job f.inputs
    (coveredAdmission check f keys) otherReplay

/-- The selected checked-history step, independent of the retained branch
probe. The caller supplies the same bounded input, preparation and replay
observation record as the checked-history worker. -/
noncomputable def historicalCoveredStep
    (check : Zcash.Primitives.Ironwood.Input → Ironwood.LocalAuthorization.Verdict) (keys : SaplingGroth16.Keys) (before : State) (frame : HistoricalFrame) :
    IO (HistoricalResult check .fullLocal (some keys)) :=
  let f : LiveFrame := frame
  coveredStep check keys before f.covered f.otherReplay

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

noncomputable def HistoricalFrame.phgrMode (frame : HistoricalFrame) : JoinSplitPlan.PhgrMode :=
  (show LiveFrame from frame).wire.sproutPhgr.mode

theorem historicalCovered_phgrWire {frame : HistoricalFrame} {scope : MixedBlockValidation.Prepared} {job : Job}
    (selected : frame.phgrMode = .standalone) (listed : job ∈ frame.coveredReceiptJobs scope) :
    job.kind ≠ .phgr :=
  JoinSplitPlan.ProofRoute.wire_no_phgr (route := (show LiveFrame from frame).wire.proofRoute) selected listed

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
    (f.wire.proofRoute.wireJobs_sublist _).subset listed
  obtain ⟨header, scripts, commitment⟩ := LocalState.Plan.wire_no_verdicts (p := plan) rfl residual
  exact ⟨header, scripts, commitment, LocalState.Plan.wire_no_orchardRecovery (p := plan) rfl residual⟩

private theorem positive_cons {row : Receipt} {rest : List Receipt} :
    (row :: rest).all Receipt.ok = true ↔ row.ok = true ∧ rest.all Receipt.ok = true := by
  simp only [List.all_cons, Bool.and_eq_true]

-- The wire guard accepts terminal refusals as prefixes. Only a wholly
-- positive input establishes that it reached every scheduled position.
private theorem checkedResidual_exact {jobs : List Job} {rows : List Receipt}
    (checked : checkResidualJobs jobs rows = .ok ()) (positive : rows.all Receipt.ok = true) :
    rows.map Receipt.job = jobs := by
  induction jobs generalizing rows with
  | nil => cases rows <;> cases checked; rfl
  | cons job jobs ih =>
    cases rows with
    | nil => cases checked
    | cons row rest =>
      have ⟨ok, later⟩ := positive_cons.mp positive
      by_cases same : job = row.job
      · subst job
        exact congrArg (row.job :: ·) (ih (by simpa [checkResidualJobs, ok] using checked) later)
      · simp [checkResidualJobs, same] at checked

-- Comparison may place an internal positive at a signature slot only if
-- verification also agrees with the supplied verdict at that occurrence.
open JoinSplitPlan in
private theorem signatureComparison_positive {prepared deployment jobs calls supplied bound}
    (binding : bindReceipts prepared (.compare deployment) jobs calls supplied = .ok bound)
    (positive : ∀ row ∈ bound, row.receipt.ok = true)
    (verified : ∀ row ∈ bound, row.signatureError Ed25519Adapter.verify deployment prepared.era = none) :
    supplied.all Receipt.ok = true := by
  induction jobs generalizing calls supplied bound with
  | nil => cases calls <;> cases supplied <;> cases binding; rfl
  | cons job jobs ih =>
    by_cases signed : job.kind = .joinSplitSignature
    · cases calls with
      | nil => simp [bindReceipts, signed, throw, throwThe] at binding
      | cons call calls =>
        cases supplied with
        | nil =>
          simp [bindReceipts, signed, bind, Except.bind, throw, throwThe] at binding
          split at binding <;> simp_all
        | cons row rest =>
          by_cases same : call.job = job
          · by_cases revision : call.input.revision = signatureRevision prepared.era
            · by_cases associated : row = call.receipt row.ok
              · cases ok : row.ok with
                | true =>
                  have attached := associated.trans (congrArg call.receipt ok)
                  cases tail : bindReceipts prepared (.compare deployment) jobs calls rest with
                  | error err => simp [bindReceipts, signed, same, revision, ite_eq_left attached, ok, tail,
                      bind, Except.bind, Except.map] at binding
                  | ok slots =>
                    simp [bindReceipts, signed, same, revision, ite_eq_left attached, ok, tail,
                      bind, Except.bind, Except.map] at binding
                    subst bound
                    exact positive_cons.mpr ⟨ok, ih tail
                      (fun r mem => positive r (List.mem_cons_of_mem _ mem))
                      (fun r mem => verified r (List.mem_cons_of_mem _ mem))⟩
                | false =>
                  have attached := associated.trans (congrArg call.receipt ok)
                  cases rest with
                  | nil =>
                    simp [bindReceipts, signed, same, revision, ite_eq_left attached, ok,
                      bind, Except.bind, pure, Except.pure] at binding
                    subst bound
                    have accepted := verified (.signature call (some false) revision) (List.mem_cons_self ..)
                    cases supported : deployment.supports prepared.era <;>
                      cases good : Ed25519Adapter.verify (deployment.adapter prepared.era) call.input <;>
                        simp [BoundReceipt.signatureError, supported, good] at accepted
                  | cons => simp [bindReceipts, signed, same, revision, ite_eq_left attached, ok,
                      bind, Except.bind, throw, throwThe] at binding
              · simp [bindReceipts, signed, same, revision, associated, bind, Except.bind, throw, throwThe] at binding
            · simp [bindReceipts, signed, same, revision, throw, throwThe] at binding
          · simp [bindReceipts, signed, same, bind, Except.bind, throw, throwThe] at binding
    · cases supplied with
      | nil => simp [bindReceipts, signed, throw, throwThe] at binding
      | cons row rest =>
        simp only [bindReceipts, signed, ↓reduceIte] at binding
        split at binding
        · rename_i unsigned
          split at binding
          · cases tail : bindReceipts prepared (.compare deployment) jobs calls rest with
            | error err => simp [tail, Except.map] at binding
            | ok slots =>
              simp [tail, Except.map] at binding
              subst bound
              exact positive_cons.mpr ⟨positive (.other row unsigned) (List.mem_cons_self ..), ih tail
                (fun r mem => positive r (List.mem_cons_of_mem _ mem))
                (fun r mem => verified r (List.mem_cons_of_mem _ mem))⟩
          · split at binding
            · rename_i stopped
              simp only [Bool.and_eq_true] at stopped
              have empty := List.isEmpty_iff.mp stopped.1
              subst rest
              have same : [.other row unsigned] = bound := Except.ok.inj binding
              subst bound
              exact positive_cons.mpr ⟨positive (.other row unsigned) (List.mem_cons_self ..), rfl⟩
            · cases binding
        · cases binding

open JoinSplitPlan in
private theorem historyNormalization_proofs {p : LocalState.Plan} {wire : HistoryWire} {supplied normalized}
    (checked : wire.rows p.scope p.residualJobs supplied = .ok normalized)
    (positive : normalized.all Receipt.ok = true) :
    ∃ intermediate, wire.proofRoute.normalize p.scope
      (Zcash.Runtime.Historical.JoinSplitSignatures.wireJobs wire.joinSplitSignatures p.residualJobs) supplied = .ok intermediate ∧
      intermediate.all Receipt.ok = true := by
  unfold HistoryWire.rows at checked
  cases proof : wire.proofRoute.normalize p.scope
      (Zcash.Runtime.Historical.JoinSplitSignatures.wireJobs wire.joinSplitSignatures p.residualJobs) supplied with
  | error err => simp [proof, bind, Except.bind, Except.mapError] at checked
  | ok intermediate =>
    refine ⟨intermediate, rfl, ?_⟩
    simp only [proof, bind, Except.bind, Except.mapError] at checked
    cases signature : wire.joinSplitSignatures with
    | none => exact (Except.ok.inj (signature ▸ checked)).symm ▸ positive
    | some mode =>
      simp only [signature] at checked
      have normalizedSignature : MixedBlockValidation.localSignatureReceipts mode p.scope intermediate p.residualJobs =
          .ok normalized := by
        cases h : MixedBlockValidation.localSignatureReceipts mode p.scope intermediate p.residualJobs with
        | error err => simp [h] at checked
        | ok rows =>
          simp only [h] at checked
          exact congrArg Except.ok (Except.ok.inj checked)
      cases mode with
      | standalone deployment =>
        rw [← LocalState.Plan.standaloneWireRows normalizedSignature]
        exact List.all_eq_true.mpr (fun row mem =>
          List.all_eq_true.mp positive row (List.mem_filter.mp mem).1)
      | compare deployment =>
        obtain ⟨_, bound, _, binding, verified, rfl⟩ := LocalState.normalization_steps normalizedSignature
        exact signatureComparison_positive binding
          (fun row member => List.all_eq_true.mp positive row.receipt (List.mem_map_of_mem member))
          (List.findSome?_eq_none_iff.mp verified)

private theorem historyNormalization_positive {p : LocalState.Plan} {wire : HistoryWire} {supplied normalized}
    (checked : wire.rows p.scope p.residualJobs supplied = .ok normalized)
    (positive : normalized.all Receipt.ok = true) : supplied.all Receipt.ok = true := by
  obtain ⟨_, proof, allOk⟩ := historyNormalization_proofs checked positive
  exact JoinSplitPlan.ProofRoute.normalize_positive proof allOk

private theorem collected_woven {plan : LocalState.Plan} {residual packet}
    (collected : StateOperations.collect plan residual = .ok packet) :
    plan.produce = .ok packet.produced ∧ plan.materialize packet.produced residual = .ok packet := by
  unfold StateOperations.collect at collected
  cases h : plan.produce with
  | error err => simp [h, bind, Except.bind] at collected
  | ok out =>
    have woven : plan.materialize out residual = .ok packet := by
      simpa only [h, bind, Except.bind] using collected
    rw [(LocalState.Plan.materialize_source woven).1]
    exact ⟨rfl, woven⟩

private theorem exactPositive {prepared jobs rows} (shapes : ExactNativeReceiptShapes prepared jobs rows) :
    rows.all Receipt.ok = true := by
  induction jobs generalizing rows with
  | nil => cases rows <;> first | exact rfl | cases shapes
  | cons _ jobs ih =>
    cases rows with
    | nil => cases shapes
    | cons row rest => exact positive_cons.mpr ⟨shapes.1.1.2.1, ih shapes.2⟩

private theorem coveredAdmission_packet {check f keys entry}
    (ready : coveredAdmission check f keys = .ok entry) :
    f.preparation = .ok entry.admitted.1 ∧
    ∃ (wire residual : List Receipt) (packet : LocalState.Materialized ⟨coveredMode, coveredReceipts, entry.admitted.1⟩),
      Zcash.Runtime.Historical.JoinSplitSignatures.decodeJson f.wire.joinSplitSignatures f.wire.finalize = .ok wire ∧
      checkResidualJobs (f.wire.jobs
        (⟨coveredMode, coveredReceipts, entry.admitted.1⟩ : LocalState.Plan).residualJobs) wire = .ok () ∧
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
              residual = .ok packet from collected, pure, Except.pure] at ready
            cases Except.ok.inj ready
            refine ⟨prep, wire, residual, packet, rfl, ?_, schedule ▸ normalized, collected, rfl, rfl⟩
            rw [← schedule]
            simp only [matchesJobs]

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

private theorem covered_published {check keys before f replayAction step out sha}
    (ran : Returned (coveredStep check keys before f replayAction) step)
    (success : step.finished = some out)
    (prepare : ∀ scope, f.preparation = .ok scope →
      MixedBlockValidation.PreparedSource sha Blake2b256.hash before f.cursor f.receivedAt scope ∧
        prepareBlock before scope.commitments.projection.block f.receivedAt = .ok scope.prepared) :
    step.installed = out.result.after ∧
      (∃ direct, step.replay = some direct ∧ HistoricalReplayAgrees out.result direct.result) ∧
      out.Completed .fullLocal (some keys) sha Blake2b256.hash Zcash.Primitives.Sinsemilla.tree tree
        before f.cursor f.receivedAt ∧
      ∃ (scope : MixedBlockValidation.Prepared),
        let plan := historicalCoveredPlan scope
        ∃ (wire residual : List Receipt) (packet : LocalState.Materialized plan),
          JoinSplitSignatures.decodeJson f.wire.joinSplitSignatures f.wire.finalize = .ok wire ∧
          wire.map Receipt.job = f.wire.jobs plan.residualJobs ∧
          f.wire.rows scope plan.residualJobs wire = .ok residual ∧
          StateOperations.collect plan residual = .ok packet ∧ LocalState.Installed plan packet out.result ∧
          prepareBlock before scope.commitments.projection.block f.receivedAt = .ok scope.prepared ∧
          f.preparation = .ok scope := by
  have success := staged_ok success
  obtain ⟨published, entered, replayed⟩ := step_trace ran
  rw [success] at published entered
  cases admission : coveredAdmission check f keys with
  | error e => simp [admission, StageReturned, Except.map] at entered
  | ok entry =>
    have ranStage : Returned (finishCovered f.job entry).run (.ok out) := by
      simp only [admission, Except.map, StageReturned] at entered
      exact entered
    have done := coveredIdeal ranStage
    have mapped : (coveredAdmission check f keys).map HistoryAdmission.admitted =
        .ok entry.admitted := by simp [admission, Except.map]
    obtain ⟨direct, _, replayEq, replayRan⟩ :=
      replayed (useLocal check .fullLocal (some keys)) entry.admitted out rfl mapped success
    obtain ⟨prepared, originalRows, residual, packet, decoded, wireJobs, normalized, collected, sprout, rows⟩ :=
      coveredAdmission_packet admission
    obtain ⟨source, bound⟩ := prepare entry.admitted.1 prepared
    refine ⟨published, ⟨direct, replayEq, (replay_returned replayRan).1⟩,
      Ironwood.finishLocalProofs_completed source bound done,
      entry.admitted.1, originalRows, residual, packet, decoded, ?_⟩
    let plan : LocalState.Plan := ⟨coveredMode, coveredReceipts, entry.admitted.1⟩
    change StateOperations.collect plan residual = .ok packet at collected
    obtain ⟨made, woven⟩ := collected_woven collected
    have installed : LocalState.Installed plan packet out.result :=
      LocalState.install_of_finish made woven (fun t found => by
        rw [sprout, LocalState.Produced.sprout, found]; rfl)
        (rows ▸ (Ironwood.finishLocalProofs_success done).1)
    have residualEq := (LocalState.Plan.materialize_source woven).2.1
    have suppliedPositive := historyNormalization_positive (p := plan) normalized
      (residualEq ▸ exactPositive installed.residual)
    exact ⟨checkedResidual_exact wireJobs suppliedPositive, normalized, collected, installed, bound, prepared⟩

/-- An actual checked-history publication has the exact original finalize
rows, typed local producers, and installed state. No covered result owes a
native meaning or any extra provider contract. The source premise concerns
preparation, independently of the selected hash route. -/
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
          frame.coveredWireRows wire ∧ wire.map Receipt.job = frame.coveredReceiptJobs scope ∧
          frame.coveredNormalizedRows scope wire residual ∧
          StateOperations.collect plan residual = .ok packet ∧ LocalState.Installed plan packet out.result := by
  obtain ⟨published, replay, completed, scope, wire, residual, packet, decoded, listed, normalized, collected,
    installed, _⟩ := covered_published ran success prepare
  change (show LiveFrame from frame).cursor = ⟨raw, 0, raw.size⟩ at original
  exact ⟨published, replay, original ▸ completed, scope, wire, residual, packet, decoded, listed, normalized,
    collected, installed⟩

/-- The PHGR equation for the actually installed sequential scope can be read
with only source preparation and local ownership, not a native PHGR verdict.
Comparison mode, if selected, was checked by the same normalizer. -/
theorem historicalCovered_phgr {check keys before frame step out sha raw}
    (ran : Returned (historicalCoveredStep check keys before frame) step)
    (success : step.finished = some out) (original : frame.original raw)
    (prepare : ∀ scope, frame.admits scope → frame.prepared sha Blake2b256.hash before scope)
    (selected : frame.phgrMode ≠ .native) :
    step.installed = out.result.after ∧
      MixedBlockValidation.PreparedSource sha Blake2b256.hash before ⟨raw, 0, raw.size⟩ frame.time
        out.result.checked.scope ∧ JoinSplitPlan.PhgrVerified out.result.checked.scope := by
  obtain ⟨published, _, completed, scope, wire, residual, packet, _, _, normalized, collected, installed⟩ :=
    historicalCovered_published ran success original prepare
  let p := historicalCoveredPlan scope
  change StateOperations.collect p residual = .ok packet at collected
  obtain ⟨_, woven⟩ := collected_woven collected
  have residualEq := (LocalState.Plan.materialize_source woven).2.1
  obtain ⟨_, proof, allOk⟩ := historyNormalization_proofs (p := p) normalized
    (residualEq ▸ exactPositive installed.residual)
  have checked := (show LiveFrame from frame).wire.proofRoute.normalize_phgrVerified selected proof allOk
  exact ⟨published, completed.source.preparation, installed.scope_eq.symm ▸ checked⟩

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

private theorem covered_refused {check keys before f otherReplay step}
    (ran : Returned (coveredStep check keys before f otherReplay) step)
    (refused : step.finished = none) : step.installed = before := by
  have publish := (step_trace ran).1
  change (step : LiveResult check .fullLocal (some keys)).staged.toOption = none at refused
  cases stage : (step : LiveResult check .fullLocal (some keys)).staged with
  | error => simpa only [HistoricalResult.installed, stage, Except.map, MixedBlockValidation.publishState] using publish
  | ok => simp [stage, Except.toOption] at refused

/-- A returned refusal never installs a partial covered packet. -/
theorem historicalCovered_refused {check keys before frame step}
    (ran : Returned (historicalCoveredStep check keys before frame) step)
    (refused : step.finished = none) : step.installed = before :=
  covered_refused ran refused

end Zcash.Runtime.Historical.RedJubjub
