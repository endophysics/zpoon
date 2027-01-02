module

public import Zcash.Runtime.Historical.WorkerScriptDelivery
public import Zcash.Runtime.Historical.WorkerResources
public import Zcash.Runtime.Historical.WorkerHashLaws
import all Zcash.Runtime.Historical.BranchRuntime
import all Zcash.Chain.Historical.BranchExec
import all Init.System.IO
import all Init.System.ST

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.WorkerAttempt

open WorkerPreparation WorkerReplay WorkerAuthorization WorkerResources
open Zcash.Chain.Historical.Branch Zcash.Validation.Historical

private theorem attempt_bind_io (act : IO α) (next : α → IO β) (s : World) :
    (act >>= next) s = EST.bind act next s := rfl

private theorem attempt_try_io (act : IO α) (handle : IO.Error → IO α) (s : World) :
    (tryCatch act handle) s = EST.tryCatch act handle s := rfl

private theorem transport_bind_raw (act : Transport α) (next : α → Transport β) (s : WorkerReplay.World) :
    (act >>= next) s = EST.bind act.run (ExceptT.bindCont next) s := rfl

/-- Separating Canopy boundary: the selected checker without the entry gate
would reject this prepared candidate's unknown anchor. The retained attempt
instead returns the legacy deployment refusal without entering that checker. -/
theorem attemptWith_canopy_unknownAnchor {p limit realize c x b s t scope tx joinSplit policy config}
    (room : c.generation < limit) (selected : p.config = some config)
    (legacy : config.deployment = .legacy)
    (next : MixedBlockValidation.selectNextPolicy c.active.state = .ok policy)
    (canopy : policy.era = .canopy)
    (localProofs : (p.actionMode != .native || p.localSapling.isSome) = true)
    (localSprout : p.localSprout = true)
    (prepared : (prepareM (realize b) c x.source).run s = .ok (.ok (.ok scope)) t)
    (anchor : MixedBlockValidation.prepareSprout scope =
      .error (.sproutConstruction (.unknownAnchor tx joinSplit))) :
    attemptWith p limit realize c x = pure (.error .signatureDeployment) ∧
      (selectedChecker p (realize b) c x).run s =
        .ok (.ok (.error (.finish (.sproutConstruction (.unknownAnchor tx joinSplit))))) t := by
  constructor
  · apply attemptWith_unsupportedEra room
    simp [Providers.rejectsNextEra, selected, next, canopy, ExecutionConfig.supportsEra, legacy,
      JoinSplitPlan.Ed25519Deployment.supports, JoinSplitPlan.signatureRevision]
    rfl
  · simp only [selectedChecker, localProofs, ↓reduceIte]
    change prepareM (realize b) c x.source s = _ at prepared
    unfold validateLocalProofsM
    change EST.bind _ _ s = _
    simp only [EST.bind, prepared, ExceptT.bindCont, localSprout, ↓reduceIte,
      anchor, Functor.map, Except.map]
    rfl

private theorem nextEra_of_preparation {p : Providers} {sha blake parent cursor receivedAt scope}
    (prepared : MixedBlockValidation.prepare sha blake parent cursor receivedAt = .ok scope)
    (allowed : p.checkEra scope = .ok ()) : p.rejectsNextEra parent = false := by
  have source := MixedBlockValidation.prepare_success_source _ _ _ _ _ _ prepared
  have next : MixedBlockValidation.selectNextPolicy parent = .ok scope.selected := by
    simp [MixedBlockValidation.selectNextPolicy, source.selectedPolicy]
  have era : scope.selected.era = scope.prepared.era :=
    (congrArg (·.era) source.effectivePolicy).symm
  cases configured : p.config with
  | none => simp [Providers.rejectsNextEra, configured]
  | some config =>
    cases supported : config.supportsEra scope.prepared.era with
    | false => simp [Providers.checkEra, configured, supported] at allowed
    | true => simp [Providers.rejectsNextEra, configured, next, era, supported]

/-- Issuance, the named mode dispatch and diagnostic delivery are consecutive
operations of the actual worker, after its budget and deployment checks.
This is not a statement about a second validation run. -/
theorem attempt_at {p realize c x limit b s u v w} {ok : Checked c x}
    (room : c.generation < limit) (era : p.rejectsNextEra c.active.state = false)
    (issued : backend p s = .ok b u)
    (checked : (selectedChecker p (realize b) c x).run u = .ok (.ok (.ok ok)) v)
    (diagnostic : reportAttempt p c ok v = .ok () w) :
    attemptWith p limit realize c x s = .ok (.ok ok) w := by
  simp only [attemptWith, Nat.not_le_of_lt room, era, Bool.false_eq_true, ↓reduceIte]
  simp only [attempt_bind_io, EST.bind, attempt_try_io, EST.tryCatch, issued, checked, diagnostic,
    EarlyReturn.runK, EarlyReturnT.return]
  rfl

/-- Full-local, partial local and comparison dispatch use the original
prepared scope and the one locally selected preauthorization token. The
result retains both inventories returned by the real staged finisher. -/
theorem local_at {providers : Providers} {b : Backend Transport} {c : Controller} {x : Candidate}
    {scope : MixedBlockValidation.Prepared} {calls : Exchanges Transport}
    {sprout : Option (MixedBlockValidation.SproutReady scope)}
    {token : Ironwood.Preauthorized providers.checkAction providers.actionMode scope}
    {out : Ironwood.Finished providers.checkAction} {s u v w z}
    (prepared : (prepareM b c x.source).run s = .ok (.ok (.ok scope)) u)
    (sprouted : (if providers.localSprout then some <$> MixedBlockValidation.prepareSprout scope else .ok none) = .ok sprout)
    (authorized : Ironwood.preauthorize providers.checkAction providers.actionMode scope = .ok token)
    (supplied : (b.authorize scope x.receipts).run u = .ok (.ok calls) v)
    (script : providers.script.check calls.receipts = true)
    (finished : (Ironwood.finishLocalProofsM providers.checkAction providers.actionMode providers.localSapling
      calls.blake calls.history calls.note calls.sapling b.job calls.noteJob scope calls.receipts sprout).run v =
        .ok (.ok (.ok out)) w)
    (inspection : (calls.inspect (.ok out.result)).run w = .ok (.ok ()) z) :
    ∃ (ok : Checked c x),
      (validateLocalProofsM providers.checkAction providers.actionMode providers.localSapling b
        providers.script providers.localSprout c x).run s = .ok (.ok (.ok ok)) z ∧
      ∃ same : out.result = ok.result, ok.localAuthorization = same ▸ out.sapling ∧
        ok.localAction = same ▸ out.action.map (⟨providers.checkAction, ·⟩) := by
  refine ⟨Checked.ofLocalProofs out, ?_, rfl,rfl,rfl⟩
  change prepareM b c x.source s = _ at prepared
  change b.authorize scope x.receipts u = _ at supplied
  change Ironwood.finishLocalProofsM providers.checkAction providers.actionMode providers.localSapling
    calls.blake calls.history calls.note calls.sapling b.job calls.noteJob scope calls.receipts sprout v = _ at finished
  change calls.inspect (.ok out.result) w = _ at inspection
  unfold validateLocalProofsM
  change EST.bind _ _ s = _
  simp only [transport_bind_raw, ExceptT.run, EST.bind, prepared, ExceptT.bindCont, sprouted, authorized, supplied,
    script, ↓reduceIte, Ironwood.finishPreauthorizedM_eq token, finished, inspection]
  rfl

/-- One source witness fixes the original plan, all normalization slots and
the final receipt vector. Nothing requires service for an unselected
scope or an arbitrary predicate on possible receipt vectors. -/
structure LocalPlan (p : Interpreters) (providers : Providers) (equihash replay : Bool)
    (parent : State) (x : Candidate) (after : State) where
  scope : MixedBlockValidation.Prepared
  prepared : MixedBlockValidation.prepare p.sha p.blake parent ⟨x.source.raw,0,x.source.raw.size⟩ x.source.receivedAt = .ok scope
  rawSize : x.source.raw.size ≤ Zcash.Types.maxBlockBytes
  era : providers.checkEra scope = .ok ()
  sprout : Option (MixedBlockValidation.SproutReady scope)
  sprouted : (if providers.localSprout then some <$> MixedBlockValidation.prepareSprout scope else .ok none) = .ok sprout
  header : (equihash && !providers.state.verdicts) = true →
    ConcreteEquihash.checkCandidate scope (suppliedRows providers replay x.receipts) = .ok ()
  proofRows : List Zcash.Primitives.Historical.Receipt
  signedRows : List Zcash.Primitives.Historical.Receipt
  capturedRows : List Zcash.Primitives.Historical.Receipt
  finishedRows : List Zcash.Primitives.Historical.Receipt
  proofSchedule : JoinSplitPlan.ProofRoute.Source scope
    (JoinSplitSignatures.wireJobs providers.joinSplitSignatures
      (externalJobs providers.state (providers.receiptMode.jobs scope)))
    providers.proofRoute (suppliedRows providers replay x.receipts) proofRows
  positive : proofRows.all (·.ok) = true
  signatureSchedule : SignatureSource providers scope proofRows signedRows
  captureSchedule : CaptureRows providers scope signedRows capturedRows
  stateSchedule : StateRows providers scope capturedRows finishedRows
  scriptCheck : providers.state.verdicts = true → providers.script.check finishedRows = true
  result : MixedBlockValidation.Accepted
  completion : WorkerCompletion.Source p providers.receiptMode scope finishedRows sprout result
  localAuthorization : WorkerCompletion.LocalAuthorizationSource providers scope
  after_eq : result.after = after

def LocalSource (p : Interpreters) (providers : Providers) (equihash replay : Bool)
    (parent : State) (x : Candidate) (after : State) : Prop :=
  Nonempty (LocalPlan p providers equihash replay parent x after)

/-- Only ready can issue. After issuance the cursor points at the tail; it
cannot become ready again until the exact checked row is acknowledged.
The full-local branch worker reserves its tree identifiers between
`prepared` and `allocated`, before creating the capture cells. -/
inductive LocalPhase where
  | ready
  | issued (input : Candidate)
  | prepared (input : Candidate)
  | allocated (input : Candidate)
  | inspected (input : Candidate)
  | checked (input : Candidate)

def LocalLive (live : LocalPhase → ReplayState) (quota : Nat) (phase : LocalPhase) : ReplayState :=
  Live (live phase) HistoryStaged.jobBound quota

/-- The only effectful premises for backend creation are the actual sequence
cell update and allocation of this issuance's audit reference. The assigned
job is the incremented value, not any value that happens to be in range. -/
abbrev advanceSequence (providers : Providers) : IO Nat :=
  providers.sequence.modifyGet fun n => (n + 1, n + 1)

theorem backend_issue_at {providers s u v job trace}
    (advance : advanceSequence providers s = .ok (job + 1) u)
    (audit : IO.mkRef ([] : List Lean.Json) u = .mk trace v) :
    ∃ b, backend providers s = .ok b v ∧ b.job = job + 1 := by
  have allocated : (liftM (IO.mkRef ([] : List Lean.Json)) : IO (IO.Ref (List Lean.Json))) u = .ok trace v := by
    change BaseIO.toEIO (IO.mkRef ([] : List Lean.Json)) u = _
    unfold BaseIO.toEIO
    rw [audit]
  have pureIO {α : Type} (a : α) (w : World) : (pure a : IO α) w = .ok a w := rfl
  unfold advanceSequence at advance
  simp only [backend, backendCore, attempt_bind_io, EST.bind, advance, allocated, pureIO]
  refine ⟨_, rfl, ?_⟩
  unfold withSproutGroth16
  split <;> rfl

/-- Provision for a single compatible source witness at the issued attempt.
The capture drives, original normalized vector and woven state all have to
agree before the remaining finite-stage turns are entered. -/
def AuthorizationSupply {p providers equihash replay parent x after}
    (source : LocalPlan p providers equihash replay parent x after) (b : Backend Transport)
    (s : World) (inspected : World → Prop) : Prop :=
  ∃ (prior : Exchanges Transport → World → Prop),
    (∀ base, b = withSproutGroth16 providers base →
      WorkerAuthorization.Turns providers base.job base.blake source.scope source.signedRows s prior) ∧
    ∀ calls t, prior calls t → calls.receipts = source.capturedRows ∧
      let calls := completedCalls providers.state calls source.finishedRows
      ∃ (before after : World → Prop), before t ∧
        WorkerScriptDelivery.Captured p.blake providers.script source.scope
          (configured providers equihash replay b).job calls.receipts calls.blake calls.inspect before after inspected ∧
        WorkerCompletion.PrimitiveTurns before after p calls providers.receiptMode
          (configured providers equihash replay b).job source.scope

theorem AuthorizationSupply.authorizes {p providers equihash replay parent x after b s inspected}
    {source : LocalPlan p providers equihash replay parent x after}
    (issued : Returned (backend providers) b) (supply : AuthorizationSupply source b s inspected) :
    ∃ (calls : Exchanges Transport) (t : World),
      ((configured providers equihash replay b).authorize source.scope x.receipts).run s = .ok (.ok calls) t ∧
      calls.noteJob < NoteTree.Wire.jobBound ∧ calls.receipts = source.finishedRows ∧
      ∃ (before after : World → Prop), before t ∧
        WorkerScriptDelivery.Captured p.blake providers.script source.scope
          (configured providers equihash replay b).job calls.receipts calls.blake calls.inspect before after inspected ∧
        WorkerCompletion.PrimitiveTurns before after p calls providers.receiptMode
          (configured providers equihash replay b).job source.scope := by
  obtain ⟨prior,turns,reached⟩ := supply
  have state := source.stateSchedule.turns (prior := prior) (post := fun calls t =>
      calls.receipts = source.finishedRows ∧
      ∃ (before after : World → Prop), before t ∧
        WorkerScriptDelivery.Captured p.blake providers.script source.scope
          (configured providers equihash replay b).job calls.receipts calls.blake calls.inspect before after inspected ∧
        WorkerCompletion.PrimitiveTurns before after p calls providers.receiptMode
          (configured providers equihash replay b).job source.scope) (fun calls t before => by
    obtain ⟨rows, done⟩ := reached calls t before
    exact ⟨rows, source.stateSchedule.completedReceipts rows, done⟩)
  exact configured_authorize_from_source issued source.era source.header (proofRows_from_source source.proofSchedule)
    source.signatureSchedule.complete turns source.positive state

/-- The primitive services are entered at the selected occurrence's phase.
All preparation requests are determined by the actual source schedule. -/
structure LocalServices (p : Interpreters) (providers : Providers)
    (equihash replay : Bool) (live : LocalPhase → ReplayState) : Prop where
  issue : ∀ c x tail job bytes s, live .ready c (x :: tail) job bytes s →
    job + 1 < HistoryStaged.jobBound →
    ∃ u v trace, advanceSequence providers s = .ok (job + 1) u ∧
      IO.mkRef ([] : List Lean.Json) u = .mk trace v ∧ live (.issued x) c tail (job + 1) bytes v
  /-- Local preparation only changes the proof's phase, not its IO world.
  The pure interpretation names the selected hash functions. -/
  interpretation : providers.localHash = true →
    p.sha = Zcash.Primitives.Sha256.hash ∧ p.blake = Zcash.Primitives.Blake2b256.hash
  enterLocalPreparation : providers.localHash = true →
    ∀ c x tail job bytes u, live (.issued x) c tail job bytes u → live (.prepared x) c tail job bytes u
  nativePrepare : providers.localHash = false →
    ∀ (c : Controller) (x : Candidate) (after : State) (b : Backend Transport) tail job bytes s u,
      LocalSource p providers equihash replay c.active.state x after →
      backend providers s = .ok b u → b.job = job → live (.issued x) c tail job bytes u →
        let active := configured providers equihash replay b
        PreparationSupply p active (demand p active x.source) u (live (.prepared x) c tail job bytes)
  /-- Choose one source witness with service for its exact captured rows.
  The original preparation and successor are fixed; the host need not
  produce every otherwise legal transcript from the same source input. -/
  authorize : ∀ (c : Controller) (x : Candidate) (after : State) (b : Backend Transport) tail job bytes s,
    LocalSource p providers equihash replay c.active.state x after →
    Returned (backend providers) b → b.job = job → live (.prepared x) c tail job bytes s →
    ∃ source : LocalPlan p providers equihash replay c.active.state x after,
      AuthorizationSupply source b s (live (.inspected x) c tail job bytes)
  diagnostic : ∀ c x (ok : Checked c x) tail job bytes s, live (.inspected x) c tail job bytes s →
    At (reportAttempt providers c ok) s (fun _ t => live (.checked x) c tail job bytes t)

/-- A one-occurrence suffix can issue the very last ABI job using the
actual backend. That counter has no space for another occurrence. -/
theorem LocalServices.issue_last {p providers equihash replay live c x job bytes s}
    (services : LocalServices p providers equihash replay live)
    (ready : live .ready c [x] job bytes s) (last : job + 2 = HistoryStaged.jobBound) :
    At (backend providers) s (fun b t =>
      b.job + 1 = HistoryStaged.jobBound ∧ live (.issued x) c [] b.job bytes t ∧
      availableJobs HistoryStaged.jobBound b.job = 0) := by
  obtain ⟨_,u,_,advance,audit,next⟩ := services.issue c x [] job bytes s ready (by omega)
  obtain ⟨b,ran,issued⟩ := backend_issue_at advance audit
  exact ⟨b,u,ran,by omega,issued.symm ▸ next,by rw [issued]; exact (last_available_job last).2⟩

/-- Execute the selected one-edge worker from source feasibility and
scoped provider effects. No whole-checker result, installed state or budget
inequality is assumed as a provider fact. -/
theorem localDelivery {p providers equihash replay live quota limit}
    (services : LocalServices p providers equihash replay live) :
    CheckedDelivery (LocalLive live quota .ready) (fun x => LocalLive live quota (.checked x))
      (LocalSource p providers equihash replay) (fun _ => True) limit
      (attemptWith providers limit (configured providers equihash replay)) := by
  intro c x tail after s job bytes permitted initial room
  obtain ⟨ready, issuances, space⟩ := initial
  obtain ⟨jobABI, more⟩ := issuances.next
  obtain ⟨_,u,_,advance,audit,alive⟩ := services.issue c x tail job bytes s ready jobABI
  obtain ⟨b,host,jobEq⟩ := backend_issue_at advance audit
  obtain ⟨original⟩ := permitted
  have issued : Returned (backend providers) b := ⟨s,u,host⟩
  have compatible : (configured providers equihash replay b).job < HistoryStaged.jobBound := by
    rwa [configured_job, jobEq]
  obtain ⟨v,ready,alive⟩ :
      TransportAt (prepareM (configured providers equihash replay b) c x.source) (.ok original.scope)
        u (live (.prepared x) c tail (job + 1) bytes) := by
    cases mode : providers.localHash with
    | false =>
      have turns := services.nativePrepare mode c x after b tail (job + 1) bytes s u
        ⟨original⟩ host jobEq alive
      exact prepare_at (c := c) (x := x.source) original.prepared original.rawSize
        (turns.needs (demand_from_source p (configured providers equihash replay b) (c := c) (x := x.source)
          original.prepared original.rawSize compatible))
    | true =>
      obtain ⟨sha, blake⟩ := services.interpretation mode
      have laws := (issuedLocalDigests mode sha blake issued).configured providers equihash replay
      exact ⟨u, prepare_at_local (c := c) (x := x.source) original.prepared original.rawSize laws,
        services.enterLocalPreparation mode c x tail (job + 1) bytes u alive⟩
  obtain ⟨source,supply⟩ :=
    services.authorize c x after b tail (job + 1) bytes v ⟨original⟩ issued jobEq alive
  have sameScope := Except.ok.inj (original.prepared.symm.trans source.prepared)
  rw [sameScope] at ready
  obtain ⟨calls,w,supplied,noteABI,rows,_,_,readyFinish,scripts,primitive⟩ := supply.authorizes issued
  obtain ⟨script, replayed, inspect⟩ := scripts.turn
  have completion := primitive.toTurns replayed
  have evidence := source.completion
  rw [← rows] at evidence
  obtain ⟨ok,y,checked,same,alive⟩ : ∃ (ok : Checked c x) (y : WorkerReplay.World),
      (selectedChecker providers (configured providers equihash replay b) c x).run u = .ok (.ok (.ok ok)) y ∧
      ok.result = source.result ∧ live (.inspected x) c tail (job + 1) bytes y := by
    cases selected : (providers.actionMode != .native || providers.localSapling.isSome) with
    | false =>
      have native : providers.receiptMode = .native := by
        cases mode : providers.actionMode <;> cases sapling : providers.localSapling <;>
          simp [Providers.receiptMode,mode,sapling] at selected ⊢ <;>
          first | rfl | exact False.elim (Bool.noConfusion (show true = false from selected))
      rw [native] at evidence completion
      obtain ⟨z,finished,afterFinish⟩ := evidence.nativeFinish_at completion compatible noteABI readyFinish
      obtain ⟨y,inspected,next⟩ := inspect source.result z afterFinish
      obtain ⟨ok,checked,resultEq,_,_⟩ := WorkerCompletion.selected_native_at selected ready source.sprouted
        supplied script finished inspected
      exact ⟨ok,y,checked,resultEq,next⟩
    | true =>
      obtain ⟨token,authorized⟩ := source.localAuthorization.preauthorize
      obtain ⟨out,valid,resultEq⟩ := evidence.localModel_success source.localAuthorization compatible noteABI
      obtain ⟨z,finished,afterFinish⟩ := completion.finishLocal source.sprout out w valid readyFinish
      obtain ⟨y,inspected,next⟩ := inspect out.result z afterFinish
      obtain ⟨ok,checked,same,_,_⟩ := local_at ready source.sprouted authorized supplied script finished inspected
      exact ⟨ok,y,by simpa only [selectedChecker,selected,↓reduceIte] using checked, same.symm.trans resultEq,next⟩
  obtain ⟨_,t,diagnostic,alive⟩ := services.diagnostic c x ok tail (job + 1) bytes y alive
  exact ⟨ok,t,attempt_at room (nextEra_of_preparation source.prepared source.era) host checked diagnostic,⟨alive,more,space⟩,
    by simpa only [install,same] using source.after_eq,trivial⟩

end Zcash.Runtime.Historical.BranchProbe.WorkerAttempt
