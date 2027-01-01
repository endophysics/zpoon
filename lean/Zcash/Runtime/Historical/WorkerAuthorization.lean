module

public import Zcash.Runtime.Historical.WorkerWorld
public import Zcash.Runtime.Historical.BranchReplay
public import Zcash.Runtime.Historical.WorkerCompletion
public import Zcash.Runtime.Historical.BranchState
public import Zcash.Runtime.Historical.WorkerScriptVM
public import Zcash.Validation.Historical.LocalStateSchedule
import all Zcash.Runtime.Historical.BranchRuntime
import all Zcash.Runtime.Historical.JoinSplitSignatures
import all Zcash.Runtime.Historical.NoteTree
import all Zcash.Runtime.Historical.ScriptTrace
import all Zcash.Validation.Historical.JoinSplitPlan.ProofSchedule
import all Init.System.IO
import all Init.System.ST

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.WorkerAuthorization

open WorkerReplay WorkerPreparation Zcash.Chain.Historical.Branch Zcash.Validation.Historical
open Zcash.Primitives Zcash.Primitives.Historical

private theorem io_bind (act : IO α) (next : α → IO β) (s : World) :
    (act >>= next) s = EST.bind act next s := rfl

private theorem transport_bind_at (act : Transport α) (next : α → Transport β) (s : World) :
    (act >>= next).run s = EST.bind act.run (ExceptT.bindCont next) s := rfl

private theorem transport_bind_raw (act : Transport α) (next : α → Transport β) (s : World) :
    (act >>= next) s = EST.bind act.run (ExceptT.bindCont next) s := rfl

private theorem transport_pure_raw (a : α) (s : World) :
    (pure a : Transport α) s = .ok (.ok a) s := rfl

private theorem io_pure (a : α) (s : World) : (pure a : IO α) s = .ok a s := rfl

private theorem liftIO_at {act : IO α} {s a t} (run : act s = .ok a t) :
    (liftM act : Transport α).run s = .ok (.ok a) t := by
  change EST.bind act _ s = _
  simp only [EST.bind, run]
  rfl

private theorem refIO_at {value : α} {s cell t} (run : IO.mkRef value s = .mk cell t) :
    (liftM (IO.mkRef value) : IO (IO.Ref α)) s = .ok cell t := by
  change BaseIO.toEIO (IO.mkRef value) s = _
  unfold BaseIO.toEIO
  rw [run]

/-- The issued native job is charged at the exact counter value of the
selected backend. Its finite ABI requirement is not the command budget. -/
structure TreeAllocation (b : NoteTree.Backend) (s : World) (job : Nat) (t : World) : Prop where
  abi : job < NoteTree.Wire.jobBound
  issue : ∃ u v, (b.nextJob.get : IO Nat) s = .ok job u ∧
    (b.nextJob.set (job + 1) : IO Unit) u = .ok () v ∧ (b.activeJob.set (some job) : IO Unit) v = .ok () t

theorem TreeAllocation.allocate {b s job t} (slot : TreeAllocation b s job t) :
    b.allocateJob s = .ok (.ok job) t := by
  obtain ⟨u,v,read,bump,claim⟩ := slot.issue
  simp [NoteTree.Backend.allocateJob, io_bind, io_pure, EST.bind, read, bump, claim, Nat.not_le_of_lt slot.abi]

/-- No Script collector is reached on a vacant plan. The checked schedule
keeps the original rows and the exact fresh replay cursor/flag. -/
theorem capture_vacant {p : Providers} {scope : MixedBlockValidation.Prepared} {job rows jobs s u t position mismatch}
    (vacant : ScriptTrace.vacantPlan scope.commitments.projection scope.prepared rows = true)
    (cursor : IO.mkRef (0 : Nat) s = .mk position u)
    (flag : IO.mkRef false u = .mk mismatch t) :
    ∃ run, ScriptTrace.captureWithOrigins p.note.path job scope.commitments.projection scope.prepared
      rows p.localHash false p.script jobs s = .ok run t ∧
      run.val = ⟨rows,#[],position,p.localHash,mismatch,p.script.enabled,#[]⟩ := by
  refine ⟨⟨⟨rows,#[],position,p.localHash,mismatch,p.script.enabled,#[]⟩, ScriptTrace.ReceiptOrigins.refl rows⟩,?_,rfl⟩
  have getCursor := refIO_at cursor
  have getFlag := refIO_at flag
  simp [ScriptTrace.captureWithOrigins, vacant, ScriptTrace.vacantCapture, io_bind, EST.bind, getCursor, getFlag, io_pure]

/-- Source normalizers use the exact jobs selected by the worker: state and
signature filtering precede the proof schedule, then signature normalization
fills its own transaction slots. These are checked computations, not effects. -/
@[no_expose] def proofRows (p : Providers) (scope : MixedBlockValidation.Prepared) (rows : List Receipt) :
    Except Failure (List Receipt) :=
  if !p.proofRoute.enabled then .ok rows else
    (p.proofRoute.normalize scope
      (JoinSplitSignatures.wireJobs p.joinSplitSignatures (externalJobs p.state (p.receiptMode.jobs scope))) rows).mapError
        (Failure.finish ∘ MixedBlockValidation.Error.joinSplitInputs)

@[no_expose] def signedRows (p : Providers) (scope : MixedBlockValidation.Prepared) (rows : List Receipt) :
    Except Failure (List Receipt) :=
  (signatureRows p scope rows (externalJobs p.state (p.receiptMode.jobs scope))).map Subtype.val

/-- The selected signature source describes original calls, association and
local verification before running the executable receipt normalizer. -/
inductive SignatureSource (p : Providers) (scope : MixedBlockValidation.Prepared) :
    List Receipt → List Receipt → Prop where
  | native (selected : p.joinSplitSignatures = none) (rows : List Receipt) : SignatureSource p scope rows rows
  | selectedLocal {mode inventory rows} (selected : p.joinSplitSignatures = some mode)
      (planned : JoinSplitPlan.plan Sha256.hash Blake2b256.hash scope.prepared scope.commitments.projection = .ok inventory)
      (source : MixedBlockValidation.LocalSignatureSource mode scope
        (externalJobs p.state (p.receiptMode.jobs scope)) inventory rows) :
      SignatureSource p scope (mode.wireReceipts rows) rows

theorem SignatureSource.complete {p scope supplied signed} (source : SignatureSource p scope supplied signed) :
    signedRows p scope supplied = .ok signed := by
  cases source with
  | native selected rows =>
    unfold signedRows signatureRows
    split
    · rfl
    · rename_i mode bad
      rw [selected] at bad
      cases bad
  | @selectedLocal mode inventory rows selected planned source =>
    have checked := source.complete planned
    unfold signedRows signatureRows
    split
    · rename_i bad
      rw [selected] at bad
      cases bad
    · rename_i mode' found
      have same := Option.some.inj (selected.symm.trans found)
      subst mode'
      split
      · rename_i e stopped
        rw [checked] at stopped
        cases stopped
      · rename_i out returned
        cases Except.ok.inj (returned.symm.trans checked)
        rfl

theorem SignatureSource.standalone_wire {p scope supplied signed deployment}
    (source : SignatureSource p scope supplied signed) (selected : p.joinSplitSignatures = some (.standalone deployment)) :
    supplied = (JoinSplitPlan.LocalSignatureMode.standalone deployment).wireReceipts signed := by
  cases source with
  | native off _ => simp [off] at selected
  | selectedLocal on _ _ => cases Option.some.inj (on.symm.trans selected); rfl

theorem proofRows_from_source {p scope supplied rows}
    (source : JoinSplitPlan.ProofRoute.Source scope
      (JoinSplitSignatures.wireJobs p.joinSplitSignatures (externalJobs p.state (p.receiptMode.jobs scope)))
      p.proofRoute supplied rows) : proofRows p scope supplied = .ok rows := by
  have normalized := source.complete
  cases selected : p.proofRoute.enabled
  · have same : supplied = rows := by
      simpa [JoinSplitPlan.ProofRoute.normalize, selected] using normalized
    simp [proofRows, selected, same]
  · simp [proofRows, selected, normalized, Except.mapError]

@[no_expose] def callsFor := @authorizeExchanges

theorem callsFor_blake (p : Providers) (fallback : List Blake2b256.Batch.Request → Transport (List Blake2b256.Batch.Reply))
    (capture : ScriptTrace.Capture) (rounds : IO.Ref (Array Lean.Json)) (noteJob : Nat) (rows : List Receipt) :
    (callsFor p fallback capture rounds noteJob rows).blake = capture.exchange fallback := by
  unfold callsFor authorizeExchanges
  rfl

theorem callsFor_receipts (p : Providers) (fallback : List Blake2b256.Batch.Request → Transport (List Blake2b256.Batch.Reply))
    (capture : ScriptTrace.Capture) (rounds : IO.Ref (Array Lean.Json)) (noteJob : Nat) (rows : List Receipt) :
    (callsFor p fallback capture rounds noteJob rows).receipts = rows := by
  unfold callsFor authorizeExchanges
  rfl

@[no_expose] def selectedCapture (p : Providers) (job : Nat) (scope : MixedBlockValidation.Prepared)
    (rows : List Receipt) (jobs : List Job) :=
  if p.state.verdicts then ScriptTrace.vacantCapture rows p.localHash p.script.enabled
  else ScriptTrace.captureWithOrigins p.note.path job scope.commitments.projection scope.prepared
    rows p.localHash false p.script jobs

private theorem vacantEffects {rows concrete localSha s u t position mismatch}
    (cursor : IO.mkRef (0 : Nat) s = .mk position u)
    (flag : IO.mkRef false u = .mk mismatch t) :
    ScriptTrace.vacantCapture rows concrete localSha s =
      .ok ⟨⟨rows,#[],position,concrete,mismatch,localSha,#[]⟩, ScriptTrace.ReceiptOrigins.refl rows⟩ t := by
  simp [ScriptTrace.vacantCapture, io_bind, EST.bind, refIO_at cursor, refIO_at flag, io_pure]

open Zcash.Runtime.Historical.WorkerScriptCapture Zcash.Runtime.Historical.WorkerScriptVM in
/-- A scoped capture may leave the normalized rows untouched, or replay
original Script sites and replace just their transcripts. This has no
provider or IO success premise; the effectful supply checks the selected
inventory at the actual issue number. -/
inductive CaptureRows (p : Providers) (scope : MixedBlockValidation.Prepared) (signed : List Receipt) :
    List Receipt → Prop where
  | vacant
      (skip : p.state.verdicts = true ∨
        ScriptTrace.vacantPlan scope.commitments.projection scope.prepared signed = true)
      (clean : p.script.enabled = true → ∀ row ∈ signed, row.scriptExecution = none) :
      CaptureRows p scope signed signed
  | scripted {job sha raw prim}
      (source : CaptureSource scope.commitments.projection scope.prepared signed
        (externalJobs p.state (p.receiptMode.jobs scope)))
      (native : p.state.verdicts = false)
      (fact : source.fact = VMFact sha raw scope.commitments.projection scope.prepared prim job p.script false)
      (nonvacant : ScriptTrace.vacantPlan scope.commitments.projection scope.prepared signed = false)
      (clean : source.inventory.SurvivorsClean) :
      CaptureRows p scope signed source.receipts

theorem CaptureRows.ofLocalVerdicts {p scope signed} (selected : p.state.verdicts = true)
    (clean : ∀ row ∈ signed, row.scriptExecution = none) :
    CaptureRows p scope signed signed :=
  .vacant (.inl selected) (fun _ => clean)

theorem CaptureRows.owned_eq {p scope signed captured} (source : CaptureRows p scope signed captured)
    (selected : p.state.verdicts = true) : captured = signed := by
  cases source with
  | vacant => rfl
  | scripted _ native => simp [selected] at native

theorem CaptureRows.owned_clean {p scope signed captured} (source : CaptureRows p scope signed captured)
    (selected : p.state.verdicts = true) :
    p.script.enabled = true → ∀ row ∈ signed, row.scriptExecution = none := by
  cases source with
  | vacant _ clean => exact clean
  | scripted _ native => simp [selected] at native

/-- Neither capture path changes an annotation other than the transcript,
even on rows that happen to carry identical or otherwise unused fields. -/
theorem CaptureRows.immutable {p scope signed captured} (source : CaptureRows p scope signed captured) :
    (captured.map fun row => { row with scriptExecution := none }) =
      signed.map fun row => { row with scriptExecution := none } := by
  cases source with
  | vacant => rfl
  | scripted origin => exact origin.inventory.originalFields

/-- The authorizer's real capture leaf. The vacant proof constructs this from
cells; nonempty scripts construct it from per-VM capture turns. The scoped
backend is not allowed to supply a successful authorizer or checked child. -/
structure CaptureAt (p : Providers) (job : Nat) (scope : MixedBlockValidation.Prepared) (rows : List Receipt)
    (s : World) (post : ScriptTrace.Capture → World → Prop) : Prop where
  capture : ∃ run t,
    selectedCapture p job scope rows (externalJobs p.state (p.receiptMode.jobs scope)) s = .ok run t ∧
    (p.script.enabled && !run.val.shaBound run.val.receipts) = false ∧
    CaptureRows p scope rows run.val.receipts ∧ post run.val t

theorem CaptureAt.vacant {p : Providers} {scope : MixedBlockValidation.Prepared} {job rows s u t position mismatch}
    {post : ScriptTrace.Capture → World → Prop}
    (skip : p.state.verdicts = true ∨ ScriptTrace.vacantPlan scope.commitments.projection scope.prepared rows = true)
    (clean : p.script.enabled = true → ∀ row ∈ rows, row.scriptExecution = none)
    (cursor : IO.mkRef (0 : Nat) s = .mk position u) (flag : IO.mkRef false u = .mk mismatch t)
    (ready : post ⟨rows,#[],position,p.localHash,mismatch,p.script.enabled,#[]⟩ t) :
    CaptureAt p job scope rows s post := by
  let cap : ScriptTrace.Capture := ⟨rows,#[],position,p.localHash,mismatch,p.script.enabled,#[]⟩
  have guard : (p.script.enabled && !cap.shaBound cap.receipts) = false := by
    cases enabled : p.script.enabled <;>
      simp [cap, ScriptTrace.Capture.shaBound, enabled, List.flatMap_eq_nil_iff]
    intro row mem
    simp [clean enabled row mem]
  have source : CaptureRows p scope rows cap.receipts := .vacant skip clean
  cases mode : p.state.verdicts
  · have vacant := skip.resolve_left (by simp [mode])
    obtain ⟨run,captured,same⟩ := capture_vacant (p := p) (job := job)
      (jobs := externalJobs p.state (p.receiptMode.jobs scope)) vacant cursor flag
    refine ⟨run,t,by simpa only [selectedCapture, mode, Bool.false_eq_true, ↓reduceIte] using captured, ?_⟩
    rw [same]
    exact ⟨guard, source, ready⟩
  · exact ⟨_,t,by simpa only [selectedCapture, mode, ↓reduceIte] using
      (vacantEffects (rows := rows) (concrete := p.localHash) (localSha := p.script.enabled) cursor flag),
      guard, source, ready⟩

open Zcash.Runtime.Historical.WorkerScriptCapture Zcash.Runtime.Historical.WorkerScriptVM in
/-- Capture provision consists of the reached allocations for a vacant
plan, or per-input Script drives for an independently described inventory.
Neither constructor assumes that the capture collector returns. -/
inductive CaptureSupply (p : Providers) (job : Nat) (scope : MixedBlockValidation.Prepared) (rows : List Receipt)
    (s : World) (post : ScriptTrace.Capture → World → Prop) : Prop where
  | vacant {u t position mismatch}
      (skip : p.state.verdicts = true ∨ ScriptTrace.vacantPlan scope.commitments.projection scope.prepared rows = true)
      (clean : p.script.enabled = true → ∀ row ∈ rows, row.scriptExecution = none)
      (cursor : IO.mkRef (0 : Nat) s = .mk position u)
      (flag : IO.mkRef false u = .mk mismatch t)
      (continued : post ⟨rows,#[],position,p.localHash,mismatch,p.script.enabled,#[]⟩ t) :
      CaptureSupply p job scope rows s post
  | scripted {live sha raw prim}
      {source : CaptureSource scope.commitments.projection scope.prepared rows
        (externalJobs p.state (p.receiptMode.jobs scope))}
      (service : CaptureService live p.note.path job scope.commitments.projection scope.prepared rows
        p.localHash false p.script (externalJobs p.state (p.receiptMode.jobs scope)) source)
      (native : p.state.verdicts = false)
      (selected : source.fact = VMFact sha raw scope.commitments.projection scope.prepared prim job p.script false)
      (entered : live s)
      (nonvacant : ScriptTrace.vacantPlan scope.commitments.projection scope.prepared rows = false)
      (clean : source.inventory.SurvivorsClean)
      (continued : ∀ (capture : ScriptTrace.Capture) (t : World),
        capture.receipts = source.receipts → capture.replies = source.replies →
        capture.concrete = p.localHash →
        service.cells.Holds .cursor capture.position 0 t →
        service.cells.Holds .mismatch capture.mismatch false t → live t → post capture t) :
      CaptureSupply p job scope rows s post

open WorkerScriptCapture WorkerScriptVM in
theorem CaptureSupply.available {p job scope rows s post} (supply : CaptureSupply p job scope rows s post) :
    CaptureAt p job scope rows s post := by
  cases supply with
  | vacant skip clean cursor flag continued => exact CaptureAt.vacant skip clean cursor flag continued
  | @scripted live sha raw prim source service native selected entered nonvacant clean continued =>
    obtain ⟨run,t,ran,receipts,replies,concrete,localSha,hashes,cursor,flag,alive⟩ :=
      service.capture s entered nonvacant
    have vm : ∃ inventory : ReceiptInventory
        (VMFact sha raw scope.commitments.projection scope.prepared prim job p.script false)
        scope.commitments.projection scope.prepared false rows source.receipts source.replies source.hash160,
        inventory.SurvivorsClean := by
      rw [← selected]
      exact ⟨source.inventory, clean⟩
    obtain ⟨inventory, unchanged⟩ := vm
    have associated := WorkerScriptVM.capture_shaBound inventory unchanged run.val receipts localSha hashes
    exact ⟨run,t,by simpa only [selectedCapture, native, Bool.false_eq_true, ↓reduceIte] using ran,
      by simpa using associated, receipts.symm ▸ CaptureRows.scripted source native selected nonvacant clean,
      continued run.val t receipts replies concrete cursor flag alive⟩

private theorem captureAttempt_at {p job scope rows jobs s run t}
    (captured : selectedCapture p job scope rows jobs s = .ok run t) :
    captureAttempt p job scope rows jobs s = .ok (.ok run) t := by
  unfold captureAttempt
  change EST.tryCatch (EST.bind (selectedCapture p job scope rows jobs) _) _ s = _
  simp only [EST.tryCatch, EST.bind, captured]
  rfl

private theorem signatureRows_at {p scope proof signed} (source : signedRows p scope proof = .ok signed) :
    ∃ bound : { rows : List Receipt // SignatureRows p scope proof (externalJobs p.state (p.receiptMode.jobs scope)) rows },
      signatureRows p scope proof (externalJobs p.state (p.receiptMode.jobs scope)) = .ok bound ∧ bound.val = signed := by
  unfold signedRows at source
  generalize equation : signatureRows p scope proof _ = res at source
  cases res with
  | error e => cases source
  | ok bound => exact ⟨bound,rfl,Except.ok.inj source⟩

/-- All turns before the finisher. The postcondition describes the bundle
built by the worker itself from its exact captured Script receipts and the
two issued native tree jobs. It cannot replace any of those fields. -/
structure Turns (p : Providers) (job : Nat) (blake : List Blake2b256.Batch.Request → Transport (List Blake2b256.Batch.Reply))
    (scope : MixedBlockValidation.Prepared) (signed : List Receipt) (s : World)
    (post : Exchanges Transport → World → Prop) : Prop where
  challenge : p.scriptChallenge = none
  dispatch : ∃ noteJob u v, TreeAllocation p.note s noteJob u ∧ TreeAllocation p.sapling u noteJob v ∧
    CaptureSupply p job scope signed v (fun captured t =>
      ∃ (rounds : IO.Ref (Array Lean.Json)) (w : World), IO.mkRef (#[] : Array Lean.Json) t = .mk rounds w ∧
        post (callsFor p blake captured rounds noteJob captured.receipts) w)

private theorem authorizeCore_at {p job blake scope proof signed s post}
    (bytes : signedRows p scope proof = .ok signed) (turns : Turns p job blake scope signed s post) :
    ∃ calls t, (authorizeCore p job blake scope proof).run s = .ok (.ok calls) t ∧
      calls.val.noteJob < NoteTree.Wire.jobBound ∧ post calls.val t := by
  obtain ⟨bound,rows,rfl⟩ := signatureRows_at bytes
  obtain ⟨noteJob,u,v,note,sapling,capture⟩ := turns.dispatch
  obtain ⟨run,t,captured,check,_,rounds,w,allocated,next⟩ := capture.available.capture
  have issuedNote := liftIO_at note.allocate
  have issuedSapling := liftIO_at sapling.allocate
  have captured := captureAttempt_at captured
  have made := liftIO_at (refIO_at allocated)
  change (liftM p.note.allocateJob : Transport _) s = _ at issuedNote
  change (liftM p.sapling.allocateJob : Transport _) u = _ at issuedSapling
  change (liftM (IO.mkRef (#[] : Array Lean.Json)) : Transport _) t = _ at made
  refine ⟨⟨callsFor p blake run.val rounds noteJob run.val.receipts,?_⟩,w,?_,note.abi,next⟩
  · intro mode selected
    exact ⟨bound.val,bound.property mode selected,run.property⟩
  · unfold authorizeCore
    simp only [transport_bind_at, transport_bind_raw, ExceptT.bindCont, ExceptT.run, ExceptT.mk, io_bind, EST.bind,
      io_pure, transport_pure_raw, rows, issuedNote, issuedSapling, BEq.rfl, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, captured, turns.challenge, check, made]
    rfl

private theorem backend_core {p b} (issued : Returned (backend p) b) :
    ∃ base, b = withSproutGroth16 p base ∧ ∀ scope rows,
      base.authorize scope rows = (·.val) <$> authorizeCore p base.job base.blake scope rows := by
  obtain ⟨s,t,ran⟩ := issued
  unfold backend at ran
  obtain ⟨core,u,opened,after⟩ := returned_bind ran
  have same := (EST.Out.ok.inj after).1
  refine ⟨core,same.symm,?_⟩
  unfold backendCore at opened
  obtain ⟨job,u,_,after⟩ := returned_bind opened
  obtain ⟨trace,_,_,ready⟩ := returned_bind after
  cases (EST.Out.ok.inj ready).1
  intro scope rows
  rfl

/-- Forward availability of the issued backend's actual authorizer. With
local Groth16 the exact proof slots are restored before local Ed25519;
comparison uses its checked native side, never a successful native fallback.
Availability speaks only of native tree job cells, the selected Script
capture, and the fresh history counter. -/
theorem backend_authorize_from_source {p b scope supplied proof signed s post}
    (issued : Returned (backend p) b)
    (proofs : proofRows p scope supplied = .ok proof)
    (signatures : signedRows p scope proof = .ok signed)
    (ready : ∀ base, b = withSproutGroth16 p base → Turns p base.job base.blake scope signed s post)
    (positive : proof.all (·.ok) = true) :
    ∃ calls t, (b.authorize scope supplied).run s = .ok (.ok calls) t ∧
      calls.noteJob < NoteTree.Wire.jobBound ∧ post calls t := by
  obtain ⟨base,same,core⟩ := backend_core issued
  obtain ⟨calls,t,ran,abi,known⟩ := authorizeCore_at signatures (ready base same)
  have opened : (base.authorize scope proof).run s = .ok (.ok calls.val) t := by
    rw [core]
    change EST.bind _ _ s = _
    change authorizeCore p base.job base.blake scope proof s = _ at ran
    simp only [EST.bind, ran, ExceptT.bindCont]
    rfl
  refine ⟨calls.val,t,?_,abi,known⟩
  rw [same]
  cases native : p.proofRoute.enabled
  · have eq : supplied = proof := Except.ok.inj (by
      simpa only [proofRows,native,Bool.not_false,↓reduceIte] using proofs)
    simpa only [withSproutGroth16,native,Bool.not_false,↓reduceIte,eq] using opened
  · have normal := proofs
    simp only [proofRows,native,Bool.not_true,Bool.false_eq_true,↓reduceIte] at normal
    change base.authorize scope proof s = _ at opened
    simp only [withSproutGroth16,native,Bool.not_true,Bool.false_eq_true,↓reduceIte,transport_bind_at,
      transport_bind_raw,EST.bind,ExceptT.bindCont, ExceptT.run, ExceptT.mk, io_pure, transport_pure_raw,
      normal,opened,sealSproutProofSchedule,positive]

/-- Applying the independent signature and proof owners is still a stable
subsequence of the original state residual; no later owner can restore a
header, Script, history commitment or Orchard recovery job. -/
theorem wireJobs_state_sublist (p : Providers) (scope : MixedBlockValidation.Prepared)
    (enabled : p.state.enabled = true) :
    (p.wireJobs (p.receiptMode.jobs scope)).Sublist (LocalState.Plan.residualJobs ⟨p.state,p.receiptMode,scope⟩) := by
  let jobs := externalJobs p.state (p.receiptMode.jobs scope)
  have signed : (JoinSplitSignatures.wireJobs p.joinSplitSignatures jobs).Sublist jobs := by
    cases selected : p.joinSplitSignatures with
    | none => simpa only [JoinSplitSignatures.wireJobs, selected] using List.Sublist.refl jobs
    | some mode => cases mode <;> simp [JoinSplitSignatures.wireJobs, selected, List.filter_sublist]
  have projected := (p.proofRoute.wireJobs_sublist _).trans signed
  simpa only [Providers.wireJobs, jobs, externalJobs, enabled, ↓reduceIte, LocalState.Plan.residualJobs,
    LocalState.Plan.jobs] using projected

theorem wireJobs_has_native_owner {p : Providers} {scope job}
    (enabled : p.state.enabled = true) (dispatched : job ∈ p.wireJobs (p.receiptMode.jobs scope)) :
    p.state.owner job.kind = .native :=
  (LocalState.Plan.mem_residualJobs.mp ((wireJobs_state_sublist p scope enabled).subset dispatched)).2

theorem wireJobs_excludes_verdicts {p : Providers} {scope job}
    (selected : p.state.verdicts = true) (dispatched : job ∈ p.wireJobs (p.receiptMode.jobs scope)) :
    job.kind ≠ .header ∧ job.kind ≠ .scripts ∧ job.kind ≠ .historyAuthCommitment := by
  have enabled : p.state.enabled = true := by simp [LocalState.Mode.enabled, selected]
  have owner := wireJobs_has_native_owner enabled dispatched
  refine ⟨?_, ?_, ?_⟩ <;> (intro kind; simp [kind, LocalState.Mode.owner, selected] at owner)

theorem wireJobs_excludes_orchardRecovery {p : Providers} {scope job}
    (selected : p.state.orchardRecovery = true) (dispatched : job ∈ p.wireJobs (p.receiptMode.jobs scope)) :
    job.kind ≠ .orchardCoinbaseRecovery := by
  have enabled : p.state.enabled = true := by simp [LocalState.Mode.enabled, selected]
  have owner := wireJobs_has_native_owner enabled dispatched
  intro kind
  simp [kind, LocalState.Mode.owner, selected] at owner

/-- The selected realization for ordinary historical or retained replay
when no optional external decorator is selected. It orders the existing
Equihash gate, local-state adapter and replay receipt projection exactly as
the branch actor does. -/
def configured (p : Providers) (equihash replay : Bool) (b : Backend Transport) : Backend Transport :=
  let build := withSelectedState p ∘ if equihash && !p.state.verdicts then withEquihash else id
  if replay then replayBackend p build b else build b

def suppliedRows (p : Providers) (replay : Bool) (original : List Receipt) : List Receipt :=
  if replay then replayReceipts p original else original

theorem configuredCall (p : Providers) (equihash replay : Bool) (b : Backend Transport)
    (scope : MixedBlockValidation.Prepared) (original : List Receipt) :
    (configured p equihash replay b).authorize scope original =
      (withSelectedState p ((if equihash && !p.state.verdicts then withEquihash else id) b)).authorize scope
        (suppliedRows p replay original) := by
  cases replay <;> rfl

theorem configured_job (p : Providers) (equihash replay : Bool) (b : Backend Transport) :
    (configured p equihash replay b).job = b.job := by
  cases replay <;> cases gate : (equihash && !p.state.verdicts) <;>
    cases enabled : p.state.enabled <;> cases config : p.config.isNone <;>
    simp [configured, replayBackend, withSelectedState, withState, withEquihash, gate, enabled, config]

/-- Passing the selected deployment gate never changes or supplies the
authorizer's return. -/
theorem selectedState_returned {p base scope rows calls}
    (ran : Returns ((withSelectedState p base).authorize scope rows) calls) :
    Returns ((withState p.state p.receiptMode base).authorize scope rows) calls := by
  cases selected : p.config.isNone with
  | true => simpa only [withSelectedState, selected, ↓reduceIte] using ran
  | false =>
    simp only [withSelectedState, selected, Bool.false_eq_true, ↓reduceIte] at ran
    obtain ⟨passed, _, ran⟩ := transport_bind ran
    cases passed
    exact ran

private theorem selectedStateAt {p base scope rows calls s t}
    (era : p.checkEra scope = .ok ())
    (run : ((withState p.state p.receiptMode base).authorize scope rows).run s = .ok (.ok calls) t) :
    ((withSelectedState p base).authorize scope rows).run s = .ok (.ok calls) t := by
  cases selected : p.config.isNone with
  | true => simpa only [withSelectedState, selected, ↓reduceIte] using run
  | false =>
    simp only [withSelectedState, selected, Bool.false_eq_true, ↓reduceIte,
      transport_bind_at, ExceptT.run, ExceptT.mk, EST.bind, io_pure, era, ExceptT.bindCont]
    exact run

private theorem gatedFromSource {base : Backend Transport} {equihash : Bool}
    {scope rows s calls t}
    (gate : equihash = true → ConcreteEquihash.checkCandidate scope rows = .ok ())
    (run : (base.authorize scope rows).run s = .ok (.ok calls) t) :
    (((if equihash then withEquihash else id) base).authorize scope rows).run s = .ok (.ok calls) t := by
  cases equihash
  · exact run
  · simpa only [↓reduceIte, withEquihash, gate rfl] using run


private theorem stateAt {state : LocalState.Mode} {mode base scope rows produced calls packet s t}
    (enabled : state.enabled = true)
    (made : LocalState.Plan.produce ⟨state,mode,scope⟩ = .ok produced)
    (issued : ((base : Backend Transport).authorize scope rows).run s = .ok (.ok calls) t)
    (woven : LocalState.Plan.materialize ⟨state,mode,scope⟩ produced calls.receipts = .ok packet) :
    ((withState state mode base).authorize scope rows).run s = .ok (.ok (stateExchanges state calls packet.receipts)) t := by
  change base.authorize scope rows s = _ at issued
  simp only [withState, enabled, Bool.not_true, Bool.false_eq_true, ↓reduceIte, made,
    Except.mapError, transport_bind_at, transport_bind_raw, io_bind, EST.bind, ExceptT.bindCont, ExceptT.run,
    ExceptT.mk, io_pure, transport_pure_raw, issued, woven]

/-- State production and weaving are independently checked on the actual
scope. If disabled, the exact base bundle remains in force. -/
inductive StateTurns (p : Providers) (scope : MixedBlockValidation.Prepared)
    (post : Exchanges Transport → World → Prop) : (Exchanges Transport → World → Prop) → Prop where
  | external {prior} (off : p.state.enabled = false)
      (continued : ∀ calls t, prior calls t → post calls t) : StateTurns p scope post prior
  | state {produced : LocalState.Produced ⟨p.state,p.receiptMode,scope⟩} {prior}
      (on : p.state.enabled = true)
      (made : LocalState.Plan.produce ⟨p.state,p.receiptMode,scope⟩ = .ok produced)
      (woven : ∀ calls t, prior calls t → ∃ packet,
        LocalState.Plan.materialize ⟨p.state,p.receiptMode,scope⟩ produced calls.receipts = .ok packet ∧
        post (stateExchanges p.state calls packet.receipts) t) :
      StateTurns p scope post prior

/-- The expected exchange bundle for either source schedule, after the base
capture returns. Only selected state mode can replace any field. -/
def completedCalls (state : LocalState.Mode) (calls : Exchanges Transport) (rows : List Receipt) :=
  if state.enabled then stateExchanges state calls rows else calls

/-- All normalization before the finite-stage finisher is tied to the
source plan; the service witness does not get to pick another packet. -/
inductive StateRows (p : Providers) (scope : MixedBlockValidation.Prepared) :
    List Receipt → List Receipt → Prop where
  | external (off : p.state.enabled = false) (rows : List Receipt) : StateRows p scope rows rows
  | assembled {out : LocalState.Produced ⟨p.state,p.receiptMode,scope⟩}
      {packet : LocalState.Materialized ⟨p.state,p.receiptMode,scope⟩} {residual}
      (on : p.state.enabled = true)
      (made : LocalState.Plan.produce ⟨p.state,p.receiptMode,scope⟩ = .ok out)
      (woven : LocalState.Plan.materialize ⟨p.state,p.receiptMode,scope⟩ out residual = .ok packet) :
      StateRows p scope residual packet.receipts

theorem StateRows.completedReceipts {p scope captured rows calls} (source : StateRows p scope captured rows)
    (same : calls.receipts = captured) :
    (completedCalls p.state calls rows).receipts = rows := by
  cases source with
  | external off _ => simpa [completedCalls, off] using same
  | assembled on _ _ => cases trees : p.state.trees <;> simp [completedCalls, on, stateExchanges, trees]

theorem StateRows.turns {p scope captured rows prior post} (source : StateRows p scope captured rows)
    (ready : ∀ calls t, prior calls t →
      calls.receipts = captured ∧ post (completedCalls p.state calls rows) t) :
    StateTurns p scope post prior := by
  cases source with
  | external off _ =>
    exact .external off (fun calls t before => by
      simpa only [completedCalls, off, Bool.false_eq_true, ↓reduceIte] using (ready calls t before).2)
  | assembled on made woven =>
    refine .state on made (fun calls t before => ?_)
    obtain ⟨same, done⟩ := ready calls t before
    exact ⟨_, same.symm ▸ woven, by simpa only [completedCalls, on, ↓reduceIte] using done⟩

/-- Full selected authorization, including state/recovery, Equihash and
retained input projection. The only IO inputs are the reached primitive
turns in `Turns`, not a successful authorizer or completion. -/
theorem configured_authorize_from_source {p b scope original proof signed s post prior equihash replay}
    (issued : Returned (backend p) b) (era : p.checkEra scope = .ok ())
    (gate : (equihash && !p.state.verdicts) = true →
      ConcreteEquihash.checkCandidate scope (suppliedRows p replay original) = .ok ())
    (proofs : proofRows p scope (suppliedRows p replay original) = .ok proof)
    (signatures : signedRows p scope proof = .ok signed)
    (turns : ∀ base, b = withSproutGroth16 p base → Turns p base.job base.blake scope signed s prior)
    (positive : proof.all (·.ok) = true)
    (state : StateTurns p scope post prior) :
    ∃ calls t, ((configured p equihash replay b).authorize scope original).run s = .ok (.ok calls) t ∧
      calls.noteJob < NoteTree.Wire.jobBound ∧ post calls t := by
  obtain ⟨calls,t,run,abi,ready⟩ := backend_authorize_from_source issued proofs signatures turns positive
  have selected := gatedFromSource gate run
  rw [configuredCall]
  cases state with
  | external off continued =>
    refine ⟨calls,t,selectedStateAt era ?_,abi,continued calls t ready⟩
    simpa only [withState,off,Bool.not_false,↓reduceIte] using selected
  | state on made woven =>
    obtain ⟨packet,bound,done⟩ := woven calls t ready
    refine ⟨stateExchanges p.state calls packet.receipts,t,selectedStateAt era (stateAt on made selected bound),?_,done⟩
    cases trees : p.state.trees <;> simpa only [stateExchanges,trees,Bool.false_eq_true,↓reduceIte] using abi

open Zcash.Chain.Historical.Selection (Book Tip replacement)
open WorkerScriptCapture WorkerScriptVM

/-- The selected coinbase row has an empty input inventory but is still
rewritten; preceding non-Script rows appear verbatim on both sides. -/
def retainedCoinbaseSource {projection prepared jobs leading original enriched replies hashes fact}
    {r : Receipt} {tx : ScriptDigest.TxView}
    (exact : ExactSuccessfulReceipts jobs (leading ++ r :: original))
    (quiet : ∀ row ∈ leading, ScriptExecution.selected projection prepared row.job = none)
    (chosen : ScriptExecution.selected projection prepared r.job = some tx)
    (admission : ScriptExecution.admitted prepared tx = true)
    (index : r.job.txIndex = 0) (coins : r.job.previousOutputs = [])
    (tail : ReceiptInventory fact projection prepared false original enriched replies hashes) :
    CaptureSource projection prepared (leading ++ r :: original) jobs :=
  CaptureSource.ofInventory exact
    ((ReceiptInventory.selected chosen admission (InputInventory.coinbase index coins) tail).prependUnselected quiet)

/-- A retained replacement position with an existing empty coinbase transcript
takes the scripted path in the real configured authorizer. With native
JoinSplit schedules and external state, its returned receipts contain the
fresh coinbase association, even though no coinbase input drives are needed.
The other rows keep their own independently supplied capture inventory. -/
theorem retained_coinbase_authorize {p b scope equihash live sha raw prim s}
    {book : Book} {tip : Tip} (edge : Fin (replacement book tip).length)
    {leading original enriched replies hashes} {r : Receipt} {tx : ScriptDigest.TxView}
    {oldVersion oldBranch}
    (retained : suppliedRows p true (replacement book tip)[edge].receipts =
      leading ++ { r with scriptExecution := some ⟨r.job, oldVersion, oldBranch, []⟩ } :: original)
    (issued : Returned (backend p) b) (era : p.checkEra scope = .ok ())
    (gate : (equihash && !p.state.verdicts) = true → ConcreteEquihash.checkCandidate scope
      (suppliedRows p true (replacement book tip)[edge].receipts) = .ok ())
    (proofMode : p.proofRoute.enabled = false) (signatureMode : p.joinSplitSignatures = none)
    (stateMode : p.state.enabled = false) (challenge : p.scriptChallenge = none)
    (exact : ExactSuccessfulReceipts (externalJobs p.state (p.receiptMode.jobs scope))
      (leading ++ { r with scriptExecution := some ⟨r.job, oldVersion, oldBranch, []⟩ } :: original))
    (quiet : ∀ row ∈ leading, ScriptExecution.selected scope.commitments.projection scope.prepared row.job = none)
    (prefixClean : ∀ row ∈ leading, row.scriptExecution = none)
    (chosen : ScriptExecution.selected scope.commitments.projection scope.prepared r.job = some tx)
    (admission : ScriptExecution.admitted scope.prepared tx = true)
    (index : r.job.txIndex = 0) (coins : r.job.previousOutputs = [])
    (tail : ReceiptInventory (VMFact sha raw scope.commitments.projection scope.prepared prim b.job p.script false)
      scope.commitments.projection scope.prepared false original enriched replies hashes)
    (restClean : tail.SurvivorsClean)
    (services : ∃ noteJob u v,
      TreeAllocation p.note s noteJob u ∧ TreeAllocation p.sapling u noteJob v ∧ live v ∧
      Nonempty (CaptureService live p.note.path b.job scope.commitments.projection scope.prepared
        (leading ++ { r with scriptExecution := some ⟨r.job, oldVersion, oldBranch, []⟩ } :: original)
        p.localHash false p.script (externalJobs p.state (p.receiptMode.jobs scope))
        (retainedCoinbaseSource exact quiet chosen admission index coins tail)))
    (rounds : ∀ t, live t → ∃ (cell : IO.Ref (Array Lean.Json)) (w : World),
      IO.mkRef (#[] : Array Lean.Json) t = .mk cell w) :
    ∃ calls t, ((configured p equihash true b).authorize scope (replacement book tip)[edge].receipts).run s =
      .ok (.ok calls) t ∧ calls.noteJob < NoteTree.Wire.jobBound ∧
      calls.receipts = leading ++ { r with scriptExecution := some ⟨r.job, ScriptExecution.version tx, tx.branch, []⟩ } :: enriched := by
  let row := { r with scriptExecution := some ⟨r.job, oldVersion, oldBranch, []⟩ }
  let supplied := leading ++ row :: original
  let fresh := leading ++ { r with scriptExecution := some ⟨r.job, ScriptExecution.version tx, tx.branch, []⟩ } :: enriched
  have signatures : SignatureSource p scope supplied supplied := .native signatureMode supplied
  have positive : supplied.all (·.ok) = true := (ordered_successful exact).1
  refine configured_authorize_from_source (prior := fun calls _ => calls.receipts = fresh)
    issued era gate ?_ signatures.complete ?_ positive (.external stateMode (fun _ _ h => h))
  · simp only [proofRows, proofMode, Bool.not_false, ↓reduceIte, retained, supplied, row]
  · intro base route
    have same : b = base := by simpa only [withSproutGroth16, proofMode, Bool.not_false, ↓reduceIte] using route
    subst base
    obtain ⟨noteJob,u,v,note,sapling,ready,⟨service⟩⟩ := services
    have native : p.state.verdicts = false := by
      cases verdicts : p.state.verdicts <;> simp [LocalState.Mode.enabled, verdicts] at stateMode ⊢
    refine ⟨challenge,noteJob,u,v,note,sapling,.scripted service native rfl ready ?_ ?_ ?_⟩
    · exact nonvacant_of_selected (r := row) (by simp [supplied]) chosen
    · exact ReceiptInventory.SurvivorsClean.prependUnselected
        (ReceiptInventory.Survivors.selected (r := row) (chosen := chosen) (allowed := admission)
          (inputs := InputInventory.coinbase (j := row.job) index coins) restClean) quiet prefixClean
    · intro capture t captured _ _ _ _ ready
      obtain ⟨cell,w,allocated⟩ := rounds t ready
      exact ⟨cell,w,allocated,captured⟩

end Zcash.Runtime.Historical.BranchProbe.WorkerAuthorization
