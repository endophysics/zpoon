module

public import Zcash.Runtime.Historical.LocalDeliverySelection
public import Zcash.Runtime.Historical.LocalDeliveryTurns
public import Zcash.Runtime.Historical.WorkerInventory
import all Zcash.Runtime.Historical.BranchAttemptReport
import all Zcash.Runtime.Historical.WorkerAttempt
import all Zcash.Runtime.Historical.WorkerCompletionSource
import all Init.System.IO
import all Init.System.ST

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.WorkerAttempt.LocalDelivery

open WorkerPreparation WorkerReplay WorkerAuthorization
open WorkerCompletion (localModel)
open WorkerScriptCapture WorkerScriptReplay
open Zcash.Chain.Historical.Branch Zcash.Validation.Historical
open Zcash.Primitives Zcash.Primitives.Historical

private theorem baseDiscard_returns {α : Type} (act : BaseIO α) (s : World) :
    ∃ t, (discard (liftM act : IO α) : IO Unit) s = .ok () t := by
  change ∃ t, EST.bind (BaseIO.toEIO act) (fun _ => pure ()) s = .ok () t
  cases ran : act s with
  | mk value t => exact ⟨t, by simp only [EST.bind, BaseIO.toEIO, ran]; rfl⟩

/-- Optional diagnostic failures are already swallowed in the real report
operation. Host tracking follows whichever world it returns, without
requiring an open or working stderr sink. -/
theorem report_returns (providers : Providers) (c : Controller) {x : Candidate}
    (ok : Checked c x) (s : World) : ∃ t, reportAttempt providers c ok s = .ok () t := by
  unfold reportAttempt traceAttempt
  dsimp only
  repeat' first | exact ⟨s,rfl⟩ | exact baseDiscard_returns _ s | split

/-- The exact interpretations implemented by the full-local exchanges. -/
structure Meaning (p : Interpreters) : Prop where
  sha : p.sha = Sha256.hash
  blake : p.blake = Blake2b256.hash
  sinsemilla : p.sinsemilla = Sinsemilla.tree
  pedersen : p.pedersen = Pedersen.Protocol.tree

/-- The selected tree owners still issue their actual clock references.
Their shared offset is independent of the preparation job after an early refusal. -/
def TreeRefs (tree : NoteTree.Backend) (job : Nat) (s t : World) : Prop :=
  ∃ u v, (tree.nextJob.get : IO Nat) s = .ok job u ∧
    (tree.nextJob.set (job + 1) : IO Unit) u = .ok () v ∧ (tree.activeJob.set (some job) : IO Unit) v = .ok () t

/-- Operational effects of the actual full-local worker, indexed by the
original candidate and the issued job. No native preparation, provider
exchange, checker, authorization or inspection callback is supplied. -/
structure Host (providers : Providers) (live : LocalPhase → ReplayState) where
  issue : ∀ c x tail last bytes s, live .ready c (x :: tail) last bytes s →
    last + 1 < HistoryStaged.jobBound →
    ∃ u v audit, advanceSequence providers s = .ok (last + 1) u ∧
      IO.mkRef ([] : List Lean.Json) u = .mk audit v ∧ live (.issued x) c tail (last + 1) bytes v
  enter : ∀ c x tail job bytes s, live (.issued x) c tail job bytes s → live (.prepared x) c tail job bytes s
  treeRefs : ∀ c x tail job bytes s, live (.prepared x) c tail job bytes s →
    ∃ noteJob u v, noteJob < NoteTree.Wire.jobBound ∧
      TreeRefs providers.note noteJob s u ∧ TreeRefs providers.sapling noteJob u v ∧
      live (.prepared x) c tail job bytes v
  cells : ∀ c x tail job bytes, HistoricalCaptureCells (live (.prepared x) c tail job bytes)
  rounds : ∀ c x tail job bytes s, live (.prepared x) c tail job bytes s →
    ∃ (rounds : IO.Ref (Array Lean.Json)) (t : World), IO.mkRef (#[] : Array Lean.Json) s = .mk rounds t ∧
      Preserves (cells c x tail job bytes).Holds s t ∧ live (.prepared x) c tail job bytes t
  inspected : ∀ c x tail job bytes s, live (.prepared x) c tail job bytes s → live (.inspected x) c tail job bytes s
  diagnostic : ∀ c x (ok : Checked c x) tail job bytes s t, live (.inspected x) c tail job bytes s →
    reportAttempt providers c ok s = .ok () t → live (.checked x) c tail job bytes t

private theorem refAllocated {α : Type} {a : α} {s t : World} {r : IO.Ref α}
    (actual : (liftM (IO.mkRef a) : IO (IO.Ref α)) s = .ok r t) : (IO.mkRef a) s = .mk r t := by
  change BaseIO.toEIO (IO.mkRef a) s = .ok r t at actual
  cases allocation : IO.mkRef a s with
  | mk cell w =>
    unfold BaseIO.toEIO at actual
    rw [allocation] at actual
    obtain ⟨rfl,rfl⟩ := EST.Out.ok.inj actual
    rfl

/-- Issue, capture and inspect through the exact references the provider-free
route actually uses. The primitive completion schedules are derived from
the issued backend and the selected local producers. -/
theorem authorizationSupply {p check deployment providers equihash replay c x after b tail bytes entry s live}
    (selected : Selection check deployment providers) (meaning : Meaning p) (host : Host providers live)
    (source : LocalPlan p providers equihash replay c.active.state x after)
    (issued : backend providers entry = .ok b s)
    (ready : live (.prepared x) c tail b.job bytes s) :
    AuthorizationSupply source b s (live (.inspected x) c tail b.job bytes) := by
  let cells := host.cells c x tail b.job bytes
  have verdicts : providers.state.verdicts = true := by rw [selected.startup.state]; rfl
  have trees : providers.state.trees = true := by rw [selected.startup.state]; rfl
  apply AuthorizationSupply.ofLocalVerdicts source verdicts meaning.blake selected.challenge cells
    (host.inspected c x tail b.job bytes)
  intro base route
  obtain ⟨noteJob,u,v,noteABI,note,sapling,next⟩ := host.treeRefs c x tail b.job bytes s ready
  obtain ⟨pos,cursorWorld,cursor,hPos,atCursor,_,_⟩ := cells.alloc .cursor 0 v next
  obtain ⟨flag,flagWorld,mismatch,hFlag,atFlag,preserve,_⟩ := cells.alloc .mismatch false cursorWorld atCursor
  obtain ⟨rounds,t,allocated,unchanged,alive⟩ := host.rounds c x tail b.job bytes flagWorld atFlag
  refine ⟨noteJob,u,v,cursorWorld,flagWorld,t,pos,flag,rounds,⟨noteABI,note⟩,⟨noteABI,sapling⟩,
    refAllocated cursor,refAllocated mismatch,allocated,?_,?_⟩
  · exact ⟨unchanged _ _ _ (preserve _ _ _ hPos), unchanged _ _ _ hFlag, alive⟩
  · have concrete := InProcess.ofIssuedLocal (p := p) (capture :=
      ⟨source.signedRows,#[],pos,providers.localHash,flag,providers.script.enabled,#[]⟩)
      (rounds := rounds) (noteJob := noteJob) (rows := source.signedRows) (finished := source.finishedRows)
      ⟨entry,s,issued⟩ route selected.startup.localHash meaning.sha meaning.blake meaning.sinsemilla meaning.pedersen trees verdicts
    rw [selected.startup.receiptMode]
    exact concrete.primitiveTurns _ _ _ _

/-- The owner-selected wire inventory has no consensus verdict requests.
This does not erase the normalized proof/signature or state receipt rows. -/
theorem wire {p check deployment providers equihash replay parent x after}
    (selected : Selection check deployment providers)
    (plan : LocalPlan p providers equihash replay parent x after) :
    providers.wireJobs (providers.receiptMode.jobs plan.scope) = [] :=
  WorkerInventory.configured_wire selected.startup
    (MixedBlockValidation.prepare_success_preparation _ _ _ _ _ _ plan.prepared)

/-- The report projects the same wire inventory from the actual normalized
receipt jobs, even though its proof/signature and state rows remain present. -/
theorem wire_receipts {p check deployment providers equihash replay parent x after}
    (selected : Selection check deployment providers)
    (plan : LocalPlan p providers equihash replay parent x after) :
    providers.wireJobs (plan.result.receipts.map Receipt.job) = [] := by
  obtain ⟨_,fold,_⟩ := plan.completion.fold
  rw [plan.completion.receipts_eq, LocalState.receipt_jobs_eq fold.exactShapes]
  exact wire selected plan

/-- Exact ordinary or replay invocation. The returned `Checked` value is
indexed by the original controller and candidate, carries the very result
of the plan (and thus its internally woven receipts), and advances exactly
one worker issuance. No successful worker or service transcript is input. -/
theorem attempt_exact {p check deployment providers equihash replay live quota limit c x tail after s last bytes}
    (selected : Selection check deployment providers) (meaning : Meaning p) (host : Host providers live)
    (plan : LocalPlan p providers equihash replay c.active.state x after)
    (initial : LocalLive live quota .ready c (x :: tail) last bytes s) (room : c.generation < limit) :
    ∃ (ok : Checked c x) (t : World),
      attemptWith providers limit (configured providers equihash replay) c x s = .ok (.ok ok) t ∧
      LocalLive live quota (.checked x) c tail (last + 1) bytes t ∧
      ok.result = plan.result ∧ (install ok).active.state = after ∧
      providers.wireJobs (providers.receiptMode.jobs ok.result.checked.scope) = [] ∧
      ∃ noteJob out, noteJob < NoteTree.Wire.jobBound ∧
        localModel p providers (last + 1) noteJob plan.scope plan.finishedRows plan.sprout = .ok out ∧
        ∃ same : out.result = ok.result, ok.localAuthorization = same ▸ out.sapling ∧
          ok.localAction = same ▸ out.action.map (⟨providers.checkAction, ·⟩) := by
  obtain ⟨ready, issuances, space⟩ := initial
  obtain ⟨jobABI, more⟩ := issuances.next
  obtain ⟨_,u,_,advance,audit,alive⟩ := host.issue c x tail last bytes s ready jobABI
  obtain ⟨b,actual,jobEq⟩ := backend_issue_at advance audit
  have issued : Returned (backend providers) b := ⟨s,u,actual⟩
  have compatible : (configured providers equihash replay b).job < HistoryStaged.jobBound := by
    rwa [configured_job, jobEq]
  have digest := (issuedLocalDigests selected.startup.localHash meaning.sha meaning.blake issued).configured
    providers equihash replay
  have prepared := prepare_at_local (c := c) (x := x.source) (s := u) plan.prepared plan.rawSize digest
  have active : live (.prepared x) c tail b.job bytes u := by
    rw [jobEq]
    exact host.enter c x tail (last + 1) bytes u alive
  have supply := authorizationSupply selected meaning host plan actual active
  rw [jobEq] at supply
  obtain ⟨calls,w,supplied,noteABI,rows,_,_,readyFinish,scripts,primitive⟩ := supply.authorizes issued
  obtain ⟨script, replayed, inspect⟩ := scripts.turn
  have completion := primitive.toTurns replayed
  have evidence := plan.completion
  rw [← rows] at evidence
  obtain ⟨token,authorized⟩ := plan.localAuthorization.preauthorize
  obtain ⟨out,valid,resultEq⟩ := evidence.localModel_success plan.localAuthorization compatible noteABI
  obtain ⟨z,finished,afterFinish⟩ := completion.finishLocal plan.sprout out w valid readyFinish
  obtain ⟨y,inspected,next⟩ := inspect out.result z afterFinish
  obtain ⟨ok,checked,same,sapling,action⟩ := local_at prepared plan.sprouted authorized supplied script finished inspected
  have localDispatch : (providers.actionMode != .native || providers.localSapling.isSome) = true := by
    rw [selected.startup.action]
    rfl
  have run : (selectedChecker providers (configured providers equihash replay b) c x).run u = .ok (.ok (.ok ok)) y := by
    simpa only [selectedChecker, localDispatch, ↓reduceIte] using checked
  have result : ok.result = plan.result := same.symm.trans resultEq
  obtain ⟨t,diagnostic⟩ := report_returns providers c ok y
  have done := host.diagnostic c x ok tail (last + 1) bytes y t next diagnostic
  refine ⟨ok,t,attempt_at room (nextEra_of_preparation plan.prepared plan.era) actual run diagnostic,
    ⟨done,more,space⟩,result,?_,?_,calls.noteJob,out,noteABI,?_,same,sapling,action⟩
  · simpa only [install, result] using plan.after_eq
  · rw [result, plan.completion.scope_eq]
    exact wire selected plan
  · simpa only [configured_job, jobEq, rows] using valid

/-- Compose with an independent, indexed source relation. The checked phase
still has the input controller; the outer worker must acknowledge the exact
occurrence before it can enter the next attempt. -/
theorem checked_from {p check deployment providers live equihash replay quota limit source}
    (selected : Selection check deployment providers) (meaning : Meaning p) (host : Host providers live)
    (realize : ∀ {parent x after}, source parent x after → LocalSource p providers equihash replay parent x after) :
    CheckedDelivery (LocalLive live quota .ready) (fun x => LocalLive live quota (.checked x))
      source (fun _ => True) limit (attemptWith providers limit (configured providers equihash replay)) := by
  intro c x tail after s last bytes allowed ready room
  obtain ⟨plan⟩ := realize allowed
  obtain ⟨ok,t,ran,next,_,child,_⟩ := attempt_exact selected meaning host plan ready room
  exact ⟨ok,t,ran,next,child,trivial⟩

/-- Internal composition point for callers that already realized the source. -/
theorem checked {p check deployment providers live equihash replay quota limit}
    (selected : Selection check deployment providers) (meaning : Meaning p) (host : Host providers live) :
    CheckedDelivery (LocalLive live quota .ready) (fun x => LocalLive live quota (.checked x))
      (LocalSource p providers equihash replay) (fun _ => True) limit
      (attemptWith providers limit (configured providers equihash replay)) :=
  checked_from selected meaning host (fun source => source)

end Zcash.Runtime.Historical.BranchProbe.WorkerAttempt.LocalDelivery
