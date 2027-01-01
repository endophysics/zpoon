module

public import Zcash.Runtime.Historical.WorkerActor
public import Zcash.Runtime.Historical.WorkerSelected
import all Zcash.Runtime.Historical.BranchProbe
import all Zcash.Runtime.ReportRefinement

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.WorkerServed

open WorkerReplay WorkerPublication WorkerAttempt WorkerAuthorization WorkerSelected WorkerActor
open Zcash.Chain.Historical Zcash.Chain.Historical.Branch Zcash.Chain.Historical.Selection
open Zcash.Validation.Historical
open Zcash.Runtime.Report Zcash.Runtime.ReportRefinement

/-- The selected worker dispatch at its actual validated session, using the
provider's residualizers for ordinary checking and internal replay. -/
@[no_expose] def dispatch (providers : Providers) (equihash : Bool) (context : AttemptContext)
    (spool : Attempts) (failed : IO.Ref Bool) (run : SelectionProbe.Session) (frame : Lean.Json) :=
  let realize := configured providers equihash false
  let wrap := persistAttempt context spool failed
  SelectionProbe.operate (candidateWith providers.joinSplitSignatures)
    (fun n => wrap (attemptWith providers n realize)) (chooseRetained providers realize wrap)
    run.book.current (some run) frame

def observed (frame : Lean.Json) : Bool := (frame.getObjValAs? Bool "observe").toOption.getD false

/-- A scoped physical writer is provided only for the actual winning step
at the end of the sealed command. The source theorem proves this step is
reached; the caller need not supply a successful claim, report or collector. -/
def Output (sink : String → IO Unit) (snapshot : State → IO Document) (ref : IO.Ref Actor) (actor : Actor)
    (context : AttemptContext) (spool : Attempts) (failed : IO.Ref Bool) (width : Nat) (full : Bool)
    (select : IO SelectionProbe.Transition) (key : Ticket) (s : WorkerReplay.World) : Prop :=
  ∀ (result : Result) t, result.status = .published →
    sealSelected spool failed select (selectionEvidence actor.controller actor.selection context.operation
      (historicalOutcome context.invocation context.owner context.operation)) s =
      .ok (publishTransition key result,true) t →
    SelectionOutput sink snapshot ref actor context spool width full (publishTransition key result) t

/-- The concrete publish arm at a fitting command frame. Input refusal is
excluded by the actual byte classifier. The selected actor writes the same
book before the first frame and after the last; `Returned` is for the exact
wrapped replay that selected it, allowing downstream conservation readback. -/
theorem serve_local_original {p root providers equihash live} {context : AttemptContext} {spool failed} {run : SelectionProbe.Session}
    {tip final s frame job priorBytes quota} {actor : Actor} {ref : IO.Ref Actor} {sink snapshot} {line : String} {ceiling : Nat}
    (wire : Lean.Json.parse line = .ok frame) (funded : line.utf8ByteSize ≤ ceiling)
    (current : actor.controller = run.book.current) (opened : actor.selection = some run)
    (op : context.operation = some "workPublish")
    (owner : context.owner = [run.book.current.generation,run.book.revision])
    (command : PublishCommand run frame (ticket run.book tip) none)
    (registry : Registry p root run.book) (selected : nominate run.book = .ok tip)
    (history : Certified p run.book.current.active)
    (route : ∀ base, rewind run.book.current.generation run.book.current.active (handles run.book tip) = .ok base →
      Itinerary (LocalSource p providers equihash true) base.state (replacement run.book tip) final)
    (agrees : ConsensusEq final tip.path.state)
    (services : LocalServices p providers equihash true live)
    (storage : AttemptStorage (live .ready) (fun input => live (.checked input))
      (fun limit => attemptWith providers limit (replayBackend providers (configured providers equihash false)))
      context spool failed quota)
    (decisionStorage : SelectedDecisionStorage (LocalLive live quota .ready) spool failed quota run (ticket run.book tip)
      (historicalOutcome context.invocation context.owner context.operation)
      (chooseRetained providers (configured providers equihash false) (persistAttempt context spool failed)
        (run.book.current.generation + (replacement run.book tip).length) run.book (ticket run.book tip)))
    (initial : live .ready (replacement run.book tip) job priorBytes s)
    (issuances : (replacement run.book tip).length ≤ WorkerResources.availableJobs HistoryStaged.jobBound job)
    (space : priorBytes ≤ quota)
    (output : Output sink snapshot ref actor context spool failed (line.utf8ByteSize + 1) (observed frame)
      (dispatch providers equihash context spool failed run frame) (ticket run.book tip) s) :
    Lean.Json.parse line = .ok frame ∧
    (∀ i byte, i < line.utf8ByteSize → byte ≠ 10 → Frames.classifyByte ceiling i byte = .extend) ∧
    Frames.classifyByte ceiling line.utf8ByteSize 10 = .finish ∧
    context.owner = [actor.controller.generation,run.book.revision] ∧
    let key := ticket run.book tip
    let select := dispatch providers equihash context spool failed run frame
    let choose := chooseRetained providers (configured providers equihash false) (persistAttempt context spool failed)
    let limit := run.book.current.generation + (replacement run.book tip).length
    At (selectedCommand sink snapshot ref actor context spool failed (line.utf8ByteSize + 1) (observed frame) select) s
      (fun _ t => ∃ result u, result.status = .published ∧
        (Returned (choose limit run.book key) result ∧ Matches result.book.current.active tip.path) ∧
        Delivered sink snapshot ref actor context spool (line.utf8ByteSize + 1) (observed frame) key result u t) := by
  refine ⟨wire,?_,Frames.classifyByte_lf ..,by rw [owner,current],?_⟩
  · intro i byte within payload
    have bound : WorkerResources.frameNeed [line] ≤ ceiling := by
      simpa [WorkerResources.frameNeed] using funded
    exact (WorkerResources.frameNeed_admits (List.mem_singleton_self line) bound within payload).1
  · apply selectedCommand_served (key := ticket run.book tip) (meaning := fun result =>
      Returned (chooseRetained providers (configured providers equihash false) (persistAttempt context spool failed)
        (run.book.current.generation + (replacement run.book tip).length) run.book (ticket run.book tip)) result ∧
          Matches result.book.current.active tip.path)
    · have derivation := local_selected_from_source command registry selected history route agrees services storage
        decisionStorage initial issuances space
      rw [current,opened,op]
      rw [op] at derivation
      exact derivation.weaken (by
        rintro _ _ ⟨result,eq,ran,published,matched,_⟩
        exact ⟨result,eq,published,ran,matched⟩)
    · exact fun result u published _ => output result u published

/-- Actual `switchCommit` gate, for the case with no pending plan or trial.
A zero-block retirement can advance the generation without publishing. -/
@[no_expose] def stagedFields (context : AttemptContext) (before : Controller) (out : Branch.Outcome) :=
  let committed := out.failure.isNone && (out.progress != 0 ||
    out.published.active.state.height < before.active.state.height)
  let o := historicalOutcome context.invocation context.owner context.operation
    (if out.failure.isNone then "ok" else "refused") out.progress committed
  WorkerDocument.decisionFields o out.published ((out.failure.map code).getD "ok")
    [("pending",text "null"),("captured",text "null")]

@[no_expose] def stagedGate (context : AttemptContext) (spool : Attempts) (failed : IO.Ref Bool)
    (before : Controller) (out : Branch.Outcome) : IO (Branch.Outcome × Bool) :=
  sealDecision (persistPublication spool failed) before out (out.published.generation != before.generation)
    (fun _ => object (stagedFields context before out))

/-- The measured *last* row must fit after the checked suffix. The source
contract provisions leaf writers, flush and the resulting counter read at
that reached offset, not a successful append or decision. -/
theorem staged_decision_from_source {p providers equihash live context spool failed}
    {c owner u b n undo blocks keys base final s stage job priorBytes quota}
    (entered : WorkerStage.Stage.Source stage owner u b n undo blocks)
    (same : c.generation = owner.generation) (undoCount : undo.length = u) (blockCount : blocks.length = b)
    (handles : selectHandles c.generation c.active.records undo = .ok keys)
    (cut : rewind c.generation c.active keys = .ok base)
    (route : Itinerary (LocalSource p providers equihash false) base.state blocks final)
    (services : LocalServices p providers equihash false live)
    (storage : AttemptStorage (live .ready) (fun input => live (.checked input))
      (fun limit => attemptWith providers limit (configured providers equihash false)) context spool failed quota)
    (initial : live .ready blocks job priorBytes s)
    (issuances : blocks.length ≤ WorkerResources.availableJobs HistoryStaged.jobBound job)
    (space : priorBytes ≤ quota) (funded : b ≤ n)
    (decision : ∀ (out : Branch.Outcome) t bytes,
      LocalLive live quota .ready [] (job + blocks.length) bytes t →
      out.failure = none → out.progress = blocks.length → out.published.active.state = final →
      out.published.generation = c.generation + max blocks.length 1 →
      ∃ (trace : ObjectTrace (stagedFields context c out)) (cursor : WorkerReplay.World → Nat → Prop),
        RowPrimitives spool failed quota t bytes (fragmentBytes trace.fragments) cursor ∧
          trace.Leaves (appendCursor cursor (separatorBytes bytes) trace.fragments)) :
    let checker := fun limit => persistAttempt context spool failed
      (attemptWith providers limit (configured providers equihash false))
    At (WorkerStage.commitStaged checker c owner.wire stage >>= stagedGate context spool failed c) s
      (fun sealed _ => sealed.2 = true ∧ sealed.1.failure = none ∧ sealed.1.progress = blocks.length ∧
        sealed.1.published.active.state = final ∧ ∃ fresh, Suffix base fresh sealed.1.published.active ∧
          fresh.map Edge.source = blocks.map Candidate.source) := by
  obtain ⟨out,t,checked,⟨bytes,ready⟩,ok,progress,last,generation,path⟩ :=
    local_staged_from_source entered same undoCount blockCount handles cut route services storage
      initial issuances space funded
  have changed : (out.published.generation != c.generation) = true := by
    have bound := Nat.le_max_right blocks.length 1
    exact bne_iff_ne.mpr (by omega)
  obtain ⟨trace,cursor,room,leaves⟩ := decision out t bytes ready ok progress last generation
  obtain ⟨u,saved⟩ := room.record (fun w _ => (trace.object leaves).documentAppend w)
  apply bind_at checked
  refine ⟨(out,true),u,?_,rfl,ok,progress,last,path⟩
  simp only [stagedGate, sealDecision, changed, ↓reduceIte, bindIO_apply, saved, afterDecision, pureIO_apply]

end Zcash.Runtime.Historical.BranchProbe.WorkerServed
