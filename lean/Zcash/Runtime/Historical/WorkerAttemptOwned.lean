module

public import Zcash.Runtime.Historical.WorkerAttempt
public import Zcash.Runtime.Historical.WorkerCompletionOwned

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.WorkerAttempt

open WorkerAuthorization WorkerReplay Zcash.Chain.Historical.Branch
open Zcash.Validation.Historical Zcash.Validation.Historical.LocalState
open Zcash.Primitives Zcash.Primitives.Historical

/-- Independent per-edge source obligations for the receipt-free verdict
route. The selected pure producers have no provider parameters. Residual
rows are independently normalized for their proof/signature owners and
have exact shapes, no external Script transcript and no external sigops.
No materialized vector, finished checker result or installed actor is input. -/
structure OwnedPlan (p : Interpreters) (providers : Providers) (replay : Bool)
    (parent : State) (x : Candidate) (after : State) where
  scope : MixedBlockValidation.Prepared
  prepared : MixedBlockValidation.prepare p.sha p.blake parent ⟨x.source.raw,0,x.source.raw.size⟩
    x.source.receivedAt = .ok scope
  original : MixedBlockValidation.PreparedSource p.sha p.blake parent ⟨x.source.raw,0,x.source.raw.size⟩
    x.source.receivedAt scope
  rawSize : x.source.raw.size ≤ Zcash.Types.maxBlockBytes
  era : providers.checkEra scope = .ok ()
  hash : p.blake = Blake2b256.hash
  selected : providers.state.verdicts = true
  profile : providers.script = ScriptLocal.combined
  sprout : Option (MixedBlockValidation.SproutReady scope)
  sprouted : (if providers.localSprout then some <$> MixedBlockValidation.prepareSprout scope else .ok none) = .ok sprout
  producers : (⟨providers.state, providers.receiptMode, scope⟩ : Plan).InputSource
  countAlignment : WorkerCompletion.SigopsAlignment scope
  proofRows : List Receipt
  signedRows : List Receipt
  proofSchedule : JoinSplitPlan.ProofRoute.Source scope
    (JoinSplitSignatures.wireJobs providers.joinSplitSignatures
      (externalJobs providers.state (providers.receiptMode.jobs scope)))
    providers.proofRoute (suppliedRows providers replay x.receipts) proofRows
  positive : proofRows.all (·.ok) = true
  signatureSchedule : SignatureSource providers scope proofRows signedRows
  residualShapes : ExactNativeReceiptShapes scope.prepared
    (⟨providers.state, providers.receiptMode, scope⟩ : Plan).residualJobs signedRows
  residualClean : ∀ r ∈ signedRows, r.scriptExecution = none
  residualCounts : ∀ r ∈ signedRows, r.sigops = 0
  localAuthorization : WorkerCompletion.LocalAuthorizationSource providers scope
  rules : let plan : Plan := ⟨providers.state, providers.receiptMode, scope⟩
    ∀ (out : Produced plan) (packet : Materialized plan) (header : MixedBlockValidation.HeaderChecked) (fold : Completion),
      plan.produce = .ok out → plan.materialize out signedRows = .ok packet → header.scope = scope →
      MixedBlockValidation.HeaderSource p.blake header →
      SourceReceiptCompletion scope.prepared plan.jobs packet.receipts 0 fold →
      ∃ completion, WorkerCompletion.WovenRules p plan packet.receipts header sprout fold completion after

def OwnedSource (p : Interpreters) (providers : Providers) (replay : Bool)
    (parent : State) (x : Candidate) (after : State) : Prop :=
  Nonempty (OwnedPlan p providers replay parent x after)

/-- The legacy Equihash gate is not requested: the original header is
proved in the owner schedule, including its non-Equihash checks. The exact
owned rows feed the existing source finisher and staged effect proof. -/
theorem OwnedPlan.complete {p providers replay parent x after}
    (source : OwnedPlan p providers replay parent x after) (equihash : Bool) :
    LocalSource p providers equihash replay parent x after := by
  obtain ⟨out, produced⟩ := Plan.produce_complete source.producers
  obtain ⟨packet, woven⟩ := Plan.materialize_complete produced source.residualShapes
  obtain ⟨profile, result, completion, successor⟩ := WorkerCompletion.ofProduced source.hash source.original
    source.selected produced woven source.residualShapes source.countAlignment.build source.residualClean source.residualCounts
    (source.rules out packet · · produced woven)
  have enabled : providers.state.enabled = true := by simp [Mode.enabled, source.selected]
  refine ⟨⟨source.scope, source.prepared, source.rawSize, source.era, source.sprout, source.sprouted, ?_,
    source.proofRows, source.signedRows, source.signedRows, packet.receipts,
    source.proofSchedule, source.positive, source.signatureSchedule,
    .ofLocalVerdicts source.selected source.residualClean, .assembled enabled produced woven, ?_,
    result, completion, source.localAuthorization, successor⟩⟩
  · simp [source.selected]
  · intro _
    exact source.profile.symm ▸ profile

open Zcash.Runtime.Historical.WorkerScriptCapture Zcash.Runtime.Historical.WorkerScriptReplay in
/-- Only reached allocations and primitive turns are host obligations for
provider-free Script capture. The actual capture and state weave are derived. -/
def LocalVerdictHost {p providers equihash replay parent x after live}
    (source : LocalPlan p providers equihash replay parent x after) (b : Backend Transport)
    (s : World) (cells : HistoricalCaptureCells live) : Prop :=
  ∀ base, b = withSproutGroth16 providers base →
      ∃ (noteJob : Nat) (u v cursorWorld flagWorld t : World) (position : IO.Ref Nat)
        (mismatch : IO.Ref Bool) (rounds : IO.Ref (Array Lean.Json)),
        TreeAllocation providers.note s noteJob u ∧ TreeAllocation providers.sapling u noteJob v ∧
        IO.mkRef (0 : Nat) v = .mk position cursorWorld ∧ IO.mkRef false cursorWorld = .mk mismatch flagWorld ∧
        IO.mkRef (#[] : Array Lean.Json) flagWorld = .mk rounds t ∧
        let capture : ScriptTrace.Capture := ⟨source.signedRows,#[],position,providers.localHash,mismatch,providers.script.enabled,#[]⟩
        let calls := completedCalls providers.state
          (callsFor providers base.blake capture rounds noteJob source.signedRows) source.finishedRows
        Indexed cells capture 0 t ∧ WorkerCompletion.PrimitiveTurns (Indexed cells capture 0) (Indexed cells capture 0)
          p calls providers.receiptMode (configured providers equihash replay b).job source.scope

open Zcash.Runtime.Historical.WorkerScriptCapture Zcash.Runtime.Historical.WorkerScriptReplay in
/-- Normalized local JoinSplit signatures already in `source.signedRows`
need neither native reissuance nor a new capture fact. -/
theorem AuthorizationSupply.ofLocalVerdicts {p providers equihash replay parent x after b s inspected live}
    (source : LocalPlan p providers equihash replay parent x after)
    (selected : providers.state.verdicts = true) (hash : p.blake = Blake2b256.hash)
    (challenge : providers.scriptChallenge = none)
    (cells : HistoricalCaptureCells live) (retire : ∀ t, live t → inspected t)
    (host : LocalVerdictHost source b s cells) :
    AuthorizationSupply source b s inspected := by
  let prior (calls : Exchanges Transport) (t : World) :=
    ∃ (base : Backend Transport) (noteJob : Nat) (position : IO.Ref Nat) (mismatch : IO.Ref Bool)
      (rounds : IO.Ref (Array Lean.Json)),
      let capture : ScriptTrace.Capture := ⟨source.signedRows,#[],position,providers.localHash,mismatch,providers.script.enabled,#[]⟩
      calls = callsFor providers base.blake capture rounds noteJob source.signedRows ∧
      Indexed cells capture 0 t ∧ WorkerCompletion.PrimitiveTurns (Indexed cells capture 0) (Indexed cells capture 0)
        p (completedCalls providers.state calls source.finishedRows) providers.receiptMode
        (configured providers equihash replay b).job source.scope
  refine ⟨prior, ?_, ?_⟩
  · intro base route
    obtain ⟨noteJob,u,v,_,_,t,position,mismatch,rounds,note,sapling,cursor,flag,allocated,ready,primitive⟩ := host base route
    exact ⟨challenge,noteJob,u,v,note,sapling,.vacant (.inl selected) (source.captureSchedule.owned_clean selected)
      cursor flag ⟨rounds,t,allocated,base,noteJob,position,mismatch,rounds,rfl,ready,primitive⟩⟩
  · intro calls t reached
    obtain ⟨base,noteJob,position,mismatch,rounds,rfl,ready,primitive⟩ := reached
    let capture : ScriptTrace.Capture := ⟨source.signedRows,#[],position,providers.localHash,mismatch,providers.script.enabled,#[]⟩
    have rows : (callsFor providers base.blake capture rounds noteJob source.signedRows).receipts = source.capturedRows :=
      (callsFor_receipts ..).trans (source.captureSchedule.owned_eq selected).symm
    refine ⟨rows, _, _, ready, ?_, primitive⟩
    have actual := WorkerScriptDelivery.Captured.ofLocalState (scope := source.scope)
      (job := (configured providers equihash replay b).job) (fallback := base.blake)
      (rounds := rounds) (noteJob := noteJob) selected (source.scriptCheck selected) cells capture rfl retire
    let calls := completedCalls providers.state
      (callsFor providers base.blake capture rounds noteJob source.signedRows) source.finishedRows
    have same : calls.receipts = source.finishedRows := source.stateSchedule.completedReceipts rows
    change WorkerScriptDelivery.Captured p.blake providers.script source.scope
      (configured providers equihash replay b).job calls.receipts calls.blake calls.inspect
      (Indexed cells capture 0) (Indexed cells capture 0) inspected
    rw [same, hash]
    exact actual

/-- Source feasibility for the exact replacement from its real common
ancestor; each subsequent edge uses the previous source-selected successor. -/
theorem owned_itinerary {p providers replay start inputs final}
    (source : Itinerary (OwnedSource p providers replay) start inputs final) (equihash : Bool) :
    Itinerary (LocalSource p providers equihash replay) start inputs final := by
  induction source with
  | here => exact .here
  | next step _ ih =>
    obtain ⟨plan⟩ := step
    exact .next (plan.complete equihash) ih

end Zcash.Runtime.Historical.BranchProbe.WorkerAttempt
