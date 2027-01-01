module

public import Zcash.Runtime.Historical.LocalDeliverySelection
public import Zcash.Runtime.Historical.LocalDeliveryTurns
public import Zcash.Runtime.Historical.WorkerInventory
import all Zcash.Runtime.Historical.BranchAttemptReport
import all Zcash.Runtime.Historical.NoteTree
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

/-- Both tree clocks hold the same next identifier at this world. This is
independent of the preparation job: the worker can refuse before reaching
either tree allocation. -/
structure TreeClock (providers : Providers) (next : Nat) (s : World) : Prop where
  note : ∃ t, (providers.note.nextJob.get : IO Nat) s = .ok next t
  sapling : ∃ t, (providers.sapling.nextJob.get : IO Nat) s = .ok next t

theorem TreeClock.unique {providers s first second}
    (a : TreeClock providers first s) (b : TreeClock providers second s) : first = second := by
  obtain ⟨_, getFirst⟩ := a.note
  obtain ⟨_, getSecond⟩ := b.note
  exact (EST.Out.ok.inj (getFirst.symm.trans getSecond)).1

private theorem allocationExhausted {tree : NoteTree.Backend} {next s}
    (clock : ∃ u, (tree.nextJob.get : IO Nat) s = .ok next u)
    (bound : NoteTree.Wire.jobBound ≤ next) :
    ∃ t, tree.allocateJob s = .ok (.error .requestLimit) t := by
  obtain ⟨u, read⟩ := clock
  have ioBind {α β} (act : IO α) (f : α → IO β) (w : World) :
      (act >>= f) w = EST.bind act f w := rfl
  unfold NoteTree.Backend.allocateJob
  simp only [ioBind, EST.bind, read, bound, ↓reduceIte]
  let refused : Except NoteTreeStaged.Error Nat := .error .requestLimit
  change ∃ t, EST.bind (EST.tryCatch tree.stop (fun _ => pure ()))
    (fun _ => pure refused) u = .ok refused t
  cases stopped : tree.stop u with
  | ok _ t => exact ⟨t, by simp only [EST.bind, EST.tryCatch, stopped]; rfl⟩
  | error _ t => exact ⟨t, by simp only [EST.bind, EST.tryCatch, stopped]; rfl⟩

/-- At the ABI boundary, either real tree allocator refuses without
issuing another identifier. The error cleanup is not an operating premise. -/
theorem TreeClock.exhausted {providers s}
    (clock : TreeClock providers NoteTree.Wire.jobBound s) :
    (∃ t, providers.note.allocateJob s = .ok (.error .requestLimit) t) ∧
    (∃ t, providers.sapling.allocateJob s = .ok (.error .requestLimit) t) :=
  ⟨allocationExhausted clock.note le_rfl,allocationExhausted clock.sapling le_rfl⟩

/-- An operation's physical world phase with its exact tree-clock value. -/
def TreeAt (providers : Providers) (live : LocalPhase → ReplayState)
    (phase : LocalPhase) (next : Nat) : ReplayState :=
  fun c rest job bytes s => live phase c rest job bytes s ∧ TreeClock providers next s

/-- At ready or checked, one paired allocation remains for each pending
occurrence. An empty suffix may retain an exhausted clock. -/
def TreeFunded (providers : Providers) (live : LocalPhase → ReplayState)
    (phase : LocalPhase) : ReplayState :=
  fun c rest job bytes s => live phase c rest job bytes s ∧
    ∃ next, TreeClock providers next s ∧ next + rest.length ≤ NoteTree.Wire.jobBound

/-- No nonempty continuation can be funded in a world whose tree clock
has reached the ABI bound, even if its raw host phase permits issuance. -/
theorem TreeFunded.exhausted {providers live phase c rest job bytes s}
    (ready : TreeFunded providers live phase c rest job bytes s)
    (exhausted : TreeClock providers NoteTree.Wire.jobBound s) : rest = [] := by
  obtain ⟨_, next, clock, room⟩ := ready
  rw [clock.unique exhausted] at room
  cases rest with
  | nil => rfl
  | cons _ _ => simp only [List.length_cons] at room; omega

/-- Operational effects of the actual full-local worker, indexed by the
original candidate and the issued job. No native preparation, provider
exchange, checker, authorization or inspection callback is supplied. -/
structure Host (providers : Providers) (live : LocalPhase → ReplayState) where
  issue : ∀ c x tail last bytes next s, TreeAt providers live .ready next c (x :: tail) last bytes s →
    last + 1 < HistoryStaged.jobBound →
    ∃ u v audit, advanceSequence providers s = .ok (last + 1) u ∧
      IO.mkRef ([] : List Lean.Json) u = .mk audit v ∧
      TreeAt providers live (.issued x) next c tail (last + 1) bytes v
  enter : ∀ c x tail job bytes s, live (.issued x) c tail job bytes s → live (.prepared x) c tail job bytes s
  /-- Allocate the already funded identifier, once. Capture has a distinct
  phase and frames the incremented clocks, not the pre-allocation clocks. -/
  treeRefs : ∀ c x tail job bytes next s, TreeAt providers live (.prepared x) next c tail job bytes s →
    next < NoteTree.Wire.jobBound →
    ∃ u v, TreeAllocation providers.note s next u ∧ TreeAllocation providers.sapling u next v ∧
      TreeAt providers live (.allocated x) (next + 1) c tail job bytes v
  cells : ∀ c x tail job bytes next, HistoricalCaptureCells (TreeAt providers live (.allocated x) next c tail job bytes)
  rounds : ∀ c x tail job bytes next s, TreeAt providers live (.allocated x) next c tail job bytes s →
    ∃ (rounds : IO.Ref (Array Lean.Json)) (t : World), IO.mkRef (#[] : Array Lean.Json) s = .mk rounds t ∧
      Preserves (cells c x tail job bytes next).Holds s t ∧ TreeAt providers live (.allocated x) next c tail job bytes t
  inspected : ∀ c x tail job bytes s, live (.allocated x) c tail job bytes s → live (.inspected x) c tail job bytes s
  diagnostic : ∀ c x (ok : Checked c x) tail job bytes next s t,
    TreeAt providers live (.inspected x) next c tail job bytes s →
    reportAttempt providers c ok s = .ok () t → TreeAt providers live (.checked x) next c tail job bytes t

/-- One pending occurrence may use the last legal identifier on both
owners. The resulting capture world is exhausted, not a new prepared world. -/
theorem Host.lastTreeRefs {providers live c x job bytes s next}
    (host : Host providers live)
    (prepared : TreeAt providers live (.prepared x) next c [] job bytes s)
    (last : next + 1 = NoteTree.Wire.jobBound) :
    ∃ u v, providers.note.allocateJob s = .ok (.ok next) u ∧
      providers.sapling.allocateJob u = .ok (.ok next) v ∧
      TreeAt providers live (.allocated x) NoteTree.Wire.jobBound c [] job bytes v ∧
      (∃ t, providers.note.allocateJob v = .ok (.error .requestLimit) t) ∧
      (∃ t, providers.sapling.allocateJob v = .ok (.error .requestLimit) t) := by
  obtain ⟨u,v,note,sapling,allocated⟩ := host.treeRefs c x [] job bytes next s prepared (by omega)
  rw [last] at allocated
  exact ⟨u,v,note.allocate,sapling.allocate,allocated,allocated.2.exhausted⟩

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
theorem authorizationSupply {p check deployment providers equihash replay c x after b tail bytes entry s live next}
    (selected : Selection check deployment providers) (meaning : Meaning p) (host : Host providers live)
    (source : LocalPlan p providers equihash replay c.active.state x after)
    (issued : backend providers entry = .ok b s)
    (ready : TreeAt providers live (.prepared x) next c tail b.job bytes s)
    (room : next < NoteTree.Wire.jobBound) :
    AuthorizationSupply source b s (TreeAt providers live (.inspected x) (next + 1) c tail b.job bytes) := by
  let cells := host.cells c x tail b.job bytes (next + 1)
  have verdicts : providers.state.verdicts = true := by rw [selected.startup.state]; rfl
  have trees : providers.state.trees = true := by rw [selected.startup.state]; rfl
  apply AuthorizationSupply.ofLocalVerdicts source verdicts meaning.blake selected.challenge cells
    (fun t reached => ⟨host.inspected c x tail b.job bytes t reached.1,reached.2⟩)
  intro base route
  obtain ⟨u,v,note,sapling,allocatedTrees⟩ := host.treeRefs c x tail b.job bytes next s ready room
  obtain ⟨pos,cursorWorld,cursor,hPos,atCursor,_,_⟩ := cells.alloc .cursor 0 v allocatedTrees
  obtain ⟨flag,flagWorld,mismatch,hFlag,atFlag,preserve,_⟩ := cells.alloc .mismatch false cursorWorld atCursor
  obtain ⟨rounds,t,allocated,unchanged,alive⟩ := host.rounds c x tail b.job bytes (next + 1) flagWorld atFlag
  refine ⟨next,u,v,cursorWorld,flagWorld,t,pos,flag,rounds,note,sapling,
    refAllocated cursor,refAllocated mismatch,allocated,?_,?_⟩
  · exact ⟨unchanged _ _ _ (preserve _ _ _ hPos), unchanged _ _ _ hFlag, alive⟩
  · have concrete := InProcess.ofIssuedLocal (p := p) (capture :=
      ⟨source.signedRows,#[],pos,providers.localHash,flag,providers.script.enabled,#[]⟩)
      (rounds := rounds) (noteJob := next) (rows := source.signedRows) (finished := source.finishedRows)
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
one worker issuance and one identifier per tree owner. -/
theorem attempt_exact_at {p check deployment providers equihash replay live quota limit c x tail after s last bytes next}
    (selected : Selection check deployment providers) (meaning : Meaning p) (host : Host providers live)
    (plan : LocalPlan p providers equihash replay c.active.state x after)
    (initial : LocalLive (fun phase => TreeAt providers live phase next) quota .ready c (x :: tail) last bytes s)
    (treeRoom : next < NoteTree.Wire.jobBound) (room : c.generation < limit) :
    ∃ (ok : Checked c x) (t : World),
      attemptWith providers limit (configured providers equihash replay) c x s = .ok (.ok ok) t ∧
      LocalLive (fun phase => TreeAt providers live phase (next + 1)) quota (.checked x) c tail (last + 1) bytes t ∧
      ok.result = plan.result ∧ (install ok).active.state = after ∧
      providers.wireJobs (providers.receiptMode.jobs ok.result.checked.scope) = [] ∧
      ∃ noteJob out, noteJob < NoteTree.Wire.jobBound ∧
        localModel p providers (last + 1) noteJob plan.scope plan.finishedRows plan.sprout = .ok out ∧
        ∃ same : out.result = ok.result, ok.localAuthorization = same ▸ out.sapling ∧
          ok.localAction = same ▸ out.action.map (⟨providers.checkAction, ·⟩) := by
  obtain ⟨ready, issuances, space⟩ := initial
  obtain ⟨jobABI, more⟩ := issuances.next
  obtain ⟨_,u,_,advance,audit,alive⟩ := host.issue c x tail last bytes next s ready jobABI
  obtain ⟨b,actual,jobEq⟩ := backend_issue_at advance audit
  have issued : Returned (backend providers) b := ⟨s,u,actual⟩
  have compatible : (configured providers equihash replay b).job < HistoryStaged.jobBound := by
    rwa [configured_job, jobEq]
  have digest := (issuedLocalDigests selected.startup.localHash meaning.sha meaning.blake issued).configured
    providers equihash replay
  have prepared := prepare_at_local (c := c) (x := x.source) (s := u) plan.prepared plan.rawSize digest
  have active : TreeAt providers live (.prepared x) next c tail b.job bytes u := by
    rw [jobEq]
    exact ⟨host.enter c x tail (last + 1) bytes u alive.1,alive.2⟩
  have supply := authorizationSupply selected meaning host plan actual active treeRoom
  rw [jobEq] at supply
  obtain ⟨calls,w,supplied,noteABI,rows,_,_,readyFinish,scripts,primitive⟩ := supply.authorizes issued
  obtain ⟨script, replayed, inspect⟩ := scripts.turn
  have completion := primitive.toTurns replayed
  have evidence := plan.completion
  rw [← rows] at evidence
  obtain ⟨token,authorized⟩ := plan.localAuthorization.preauthorize
  obtain ⟨out,valid,resultEq⟩ := evidence.localModel_success plan.localAuthorization compatible noteABI
  obtain ⟨z,finished,afterFinish⟩ := completion.finishLocal plan.sprout out w valid readyFinish
  obtain ⟨y,inspected,atInspection⟩ := inspect out.result z afterFinish
  obtain ⟨ok,checked,same,sapling,action⟩ := local_at prepared plan.sprouted authorized supplied script finished inspected
  have localDispatch : (providers.actionMode != .native || providers.localSapling.isSome) = true := by
    rw [selected.startup.action]
    rfl
  have run : (selectedChecker providers (configured providers equihash replay b) c x).run u = .ok (.ok (.ok ok)) y := by
    simpa only [selectedChecker, localDispatch, ↓reduceIte] using checked
  have result : ok.result = plan.result := same.symm.trans resultEq
  obtain ⟨t,diagnostic⟩ := report_returns providers c ok y
  have done := host.diagnostic c x ok tail (last + 1) bytes (next + 1) y t atInspection diagnostic
  refine ⟨ok,t,attempt_at room (nextEra_of_preparation plan.prepared plan.era) actual run diagnostic,
    ⟨done,more,space⟩,result,?_,?_,calls.noteJob,out,noteABI,?_,same,sapling,action⟩
  · simpa only [install, result] using plan.after_eq
  · rw [result, plan.completion.scope_eq]
    exact wire selected plan
  · simpa only [configured_job, jobEq, rows] using valid

/-- Run one exact worker invocation and discharge one unit of the finite
tree reserve. The residual reserve belongs to the actual checked world. -/
theorem attempt_exact {p check deployment providers equihash replay live quota limit c x tail after s last bytes}
    (selected : Selection check deployment providers) (meaning : Meaning p) (host : Host providers live)
    (plan : LocalPlan p providers equihash replay c.active.state x after)
    (initial : LocalLive (TreeFunded providers live) quota .ready c (x :: tail) last bytes s)
    (room : c.generation < limit) :
    ∃ (ok : Checked c x) (t : World),
      attemptWith providers limit (configured providers equihash replay) c x s = .ok (.ok ok) t ∧
      LocalLive (TreeFunded providers live) quota (.checked x) c tail (last + 1) bytes t ∧
      ok.result = plan.result ∧ (install ok).active.state = after ∧
      providers.wireJobs (providers.receiptMode.jobs ok.result.checked.scope) = [] ∧
      ∃ noteJob out, noteJob < NoteTree.Wire.jobBound ∧
        localModel p providers (last + 1) noteJob plan.scope plan.finishedRows plan.sprout = .ok out ∧
        ∃ same : out.result = ok.result, ok.localAuthorization = same ▸ out.sapling ∧
          ok.localAction = same ▸ out.action.map (⟨providers.checkAction, ·⟩) := by
  obtain ⟨⟨ready,next,clock,funded⟩,issuances,space⟩ := initial
  simp only [List.length_cons] at funded
  obtain ⟨ok,t,ran,⟨⟨done,advanced⟩,more,remaining⟩,rest⟩ :=
    attempt_exact_at selected meaning host plan ⟨⟨ready,clock⟩,issuances,space⟩ (by omega) room
  exact ⟨ok,t,ran,⟨⟨done,next + 1,advanced,by omega⟩,more,remaining⟩,rest⟩

/-- Compose with an independent, indexed source relation. The checked phase
still has the input controller; the outer worker must acknowledge the exact
occurrence before it can enter the next attempt. -/
theorem checked_from {p check deployment providers live equihash replay quota limit source}
    (selected : Selection check deployment providers) (meaning : Meaning p) (host : Host providers live)
    (realize : ∀ {parent x after}, source parent x after → LocalSource p providers equihash replay parent x after) :
    CheckedDelivery (LocalLive (TreeFunded providers live) quota .ready)
      (fun x => LocalLive (TreeFunded providers live) quota (.checked x))
      source (fun _ => True) limit (attemptWith providers limit (configured providers equihash replay)) := by
  intro c x tail after s last bytes allowed ready room
  obtain ⟨plan⟩ := realize allowed
  obtain ⟨ok,t,ran,next,_,child,_⟩ := attempt_exact selected meaning host plan ready room
  exact ⟨ok,t,ran,next,child,trivial⟩

/-- Internal composition point for callers that already realized the source. -/
theorem checked {p check deployment providers live equihash replay quota limit}
    (selected : Selection check deployment providers) (meaning : Meaning p) (host : Host providers live) :
    CheckedDelivery (LocalLive (TreeFunded providers live) quota .ready)
      (fun x => LocalLive (TreeFunded providers live) quota (.checked x))
      (LocalSource p providers equihash replay) (fun _ => True) limit
      (attemptWith providers limit (configured providers equihash replay)) :=
  checked_from selected meaning host (fun source => source)

end Zcash.Runtime.Historical.BranchProbe.WorkerAttempt.LocalDelivery
