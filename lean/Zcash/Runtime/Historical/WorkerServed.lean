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
    (select : IO SelectionProbe.Transition) (key : Ticket) (s : WorkerReplay.World)
    (acknowledged : Result → WorkerReplay.World → Prop) (ack : List ByteArray) : Prop :=
  ∀ (result : Result) t, result.status = .published →
    sealSelected spool failed select (selectionEvidence actor.controller actor.selection context.operation
      (historicalOutcome context.invocation context.owner context.operation)) s =
      .ok (publishTransition key result,true) t →
    acknowledged result t →
    SelectionOutput sink snapshot ref actor context spool width full (publishTransition key result) t ack

/-- The concrete publish arm at a fitting command frame. Input refusal is
excluded by the actual byte classifier. The selected actor writes the same
book before the first frame and after the last; `Returned` is for the exact
wrapped replay that selected it, allowing downstream conservation readback. -/
theorem serve_local_original {p root providers equihash live} {context : AttemptContext} {spool failed} {run : SelectionProbe.Session}
    {tip final s frame job} {actor : Actor} {ref : IO.Ref Actor} {sink snapshot} {line : String} {ceiling : Nat}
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
    (rows : CommandRows)
    (storage :
      let origin := ReplayOrigin.selected run.book tip job 0 s
      AttemptStorage (live .ready) (fun input => live (.checked input)) origin rows
        (attemptWith providers origin.limit (replayBackend providers (configured providers equihash false))) context spool failed)
    (decisionStorage :
      let origin := ReplayOrigin.selected run.book tip job 0 s
      let checker := attemptWith providers origin.limit (replayBackend providers (configured providers equihash false))
      SelectedDecisionStorage (AttemptReady (live .ready) HistoryStaged.jobBound origin rows checker context spool failed)
        origin rows spool failed run (ticket run.book tip)
        (historicalOutcome context.invocation context.owner context.operation)
        (chooseRetained providers (configured providers equihash false) (persistAttempt context spool failed)
          origin.limit run.book (ticket run.book tip)))
    (initial : ∀ base, rewind run.book.current.generation run.book.current.active (handles run.book tip) = .ok base →
      live .ready ⟨base,run.book.current.generation⟩ (replacement run.book tip) job 0 s)
    (issuances : (replacement run.book tip).length ≤ WorkerResources.availableJobs HistoryStaged.jobBound job)
    (measured : rows.attempts.length = (replacement run.book tip).length)
    (output :
      let origin := ReplayOrigin.selected run.book tip job 0 s
      let checker := attemptWith providers origin.limit (replayBackend providers (configured providers equihash false))
      Output sink snapshot ref actor context spool failed (line.utf8ByteSize + 1) (observed frame)
        (dispatch providers equihash context spool failed run frame) (ticket run.book tip) s
        (SelectedAcknowledged origin rows checker context spool failed run (ticket run.book tip)
          (historicalOutcome context.invocation context.owner context.operation)
          (chooseRetained providers (configured providers equihash false) (persistAttempt context spool failed)
            origin.limit run.book (ticket run.book tip))) rows.fragments) :
    Lean.Json.parse line = .ok frame ∧
    (∀ i byte, i < line.utf8ByteSize → byte ≠ 10 → Frames.classifyByte ceiling i byte = .extend) ∧
    Frames.classifyByte ceiling line.utf8ByteSize 10 = .finish ∧
    context.owner = [actor.controller.generation,run.book.revision] ∧
    let key := ticket run.book tip
    let select := dispatch providers equihash context spool failed run frame
    let choose := chooseRetained providers (configured providers equihash false) (persistAttempt context spool failed)
    let origin := ReplayOrigin.selected run.book tip job 0 s
    let checker := attemptWith providers origin.limit (replayBackend providers (configured providers equihash false))
    At (selectedCommand sink snapshot ref actor context spool failed (line.utf8ByteSize + 1) (observed frame) select) s
      (fun _ t => ∃ result u, result.status = .published ∧
        (Returned (choose origin.limit run.book key) result ∧ Matches result.book.current.active tip.path ∧
          SelectedAcknowledged origin rows checker context spool failed run key
            (historicalOutcome context.invocation context.owner context.operation)
            (choose origin.limit run.book key) result u) ∧
        Delivered sink snapshot ref actor context spool (line.utf8ByteSize + 1) (observed frame) key result u t rows.fragments) := by
  refine ⟨wire,?_,Frames.classifyByte_lf ..,by rw [owner,current],?_⟩
  · intro i byte within payload
    have bound : WorkerResources.frameNeed [line] ≤ ceiling := by
      simpa [WorkerResources.frameNeed] using funded
    exact (WorkerResources.frameNeed_admits (List.mem_singleton_self line) bound within payload).1
  · let origin := ReplayOrigin.selected run.book tip job 0 s
    let checker := attemptWith providers origin.limit (replayBackend providers (configured providers equihash false))
    let choose := chooseRetained providers (configured providers equihash false) (persistAttempt context spool failed)
      origin.limit run.book (ticket run.book tip)
    apply selectedCommand_served (key := ticket run.book tip) (meaning := fun result t =>
      Returned choose result ∧ Matches result.book.current.active tip.path ∧
        SelectedAcknowledged origin rows checker context spool failed run (ticket run.book tip)
          (historicalOutcome context.invocation context.owner context.operation) choose result t)
    · have derivation := local_selected_from_source command registry selected history route agrees services storage
        decisionStorage initial issuances measured
      rw [current,opened,op]
      rw [op] at derivation
      exact derivation.weaken (by
        rintro _ _ ⟨result,eq,ran,published,matched,_,_,acknowledged⟩
        exact ⟨result,eq,published,ran,matched,acknowledged⟩)
    · exact fun result u published meaning sealed => output result u published sealed meaning.2.2

/-- Actual `switchCommit` gate, for the case with no pending plan or trial.
A zero-block retirement can advance the generation without publishing. -/
@[no_expose] def stagedFields (context : AttemptContext) (before : Controller) (out : Branch.Outcome) :=
  let committed := out.failure.isNone && (out.progress != 0 ||
    out.published.active.state.height < before.active.state.height)
  let o := historicalOutcome context.invocation context.owner context.operation
    (if out.failure.isNone then "ok" else "refused") out.progress committed
  WorkerDocument.decisionFields o out.published ((out.failure.map code).getD "ok")
    [("pending",Series.text "null"),("captured",Series.text "null")]

@[no_expose] def stagedGate (context : AttemptContext) (spool : Attempts) (failed : IO.Ref Bool)
    (before : Controller) (out : Branch.Outcome) : IO (Branch.Outcome × Bool) :=
  sealDecision (persistPublication spool failed) before out (out.published.generation != before.generation)
    (fun _ => (Series.object (stagedFields context before out)).document)

/-- The measured decision is charged after the complete checked suffix.
The host supplies append operations at that reached offset, not a
successful append or decision. -/
theorem staged_decision_from_source {p providers equihash live context spool failed}
    {c owner u b n undo blocks keys base final s stage job priorBytes}
    (entered : WorkerStage.Stage.Source stage owner u b n undo blocks)
    (same : c.generation = owner.generation) (undoCount : undo.length = u) (blockCount : blocks.length = b)
    (handles : selectHandles c.generation c.active.records undo = .ok keys)
    (cut : rewind c.generation c.active keys = .ok base)
    (route : Itinerary (LocalSource p providers equihash false) base.state blocks final)
    (services : LocalServices p providers equihash false live)
    (rows : CommandRows)
    (storage :
      let origin : ReplayOrigin := ⟨c,keys,blocks,job,priorBytes,s⟩
      AttemptStorage (live .ready) (fun input => live (.checked input)) origin rows
        (attemptWith providers origin.limit (configured providers equihash false)) context spool failed)
    (initial : live .ready ⟨base,c.generation⟩ blocks job priorBytes s)
    (issuances : blocks.length ≤ WorkerResources.availableJobs HistoryStaged.jobBound job)
    (measured : rows.attempts.length = blocks.length) (funded : b ≤ n)
    (decision :
      let origin : ReplayOrigin := ⟨c,keys,blocks,job,priorBytes,s⟩
      let checker := attemptWith providers origin.limit (configured providers equihash false)
      ∀ (out : Branch.Outcome) t bytes,
        AttemptReady (live .ready) HistoryStaged.jobBound origin rows checker context spool failed
          (origin.terminal out.published.active) [] (job + blocks.length) bytes t →
        out.failure = none → out.progress = blocks.length → out.published.active.state = final →
        out.published.generation = c.generation + max blocks.length 1 →
        let trace := WorkerDocument.StagedDecisionTrace.canonical (stagedFields context c out)
        ∃ cursor, trace.fragments = rows.decision ∧
          RowHost spool failed t bytes (fragmentBytes trace.fragments) cursor) :
    let checker := fun limit => persistAttempt context spool failed
      (attemptWith providers limit (configured providers equihash false))
    At (WorkerStage.commitStaged checker c owner.wire stage >>= stagedGate context spool failed c) s
      (fun sealed _ => sealed.2 = true ∧ sealed.1.failure = none ∧ sealed.1.progress = blocks.length ∧
        sealed.1.published.active.state = final ∧ ∃ fresh, Suffix base fresh sealed.1.published.active ∧
          fresh.map Edge.source = blocks.map Candidate.source) := by
  obtain ⟨out,t,checked,⟨bytes,ready⟩,ok,progress,last,generation,path⟩ :=
    local_staged_from_source entered same undoCount blockCount handles cut route services storage
      initial issuances measured funded
  have changed : (out.published.generation != c.generation) = true := by
    have bound := Nat.le_max_right blocks.length 1
    exact bne_iff_ne.mpr (by omega)
  obtain ⟨cursor,payload,host⟩ := decision out t bytes ready ok progress last generation
  obtain ⟨pending,prior⟩ := ready.2
  have empty : pending = [] := by simpa using prior.remaining measured
  subst pending
  have exactCharge := prior.terminal_charge (rows := rows)
  let trace := WorkerDocument.StagedDecisionTrace.canonical (stagedFields context c out)
  have room : RowPrimitives spool failed (rows.quota priorBytes) t bytes (fragmentBytes trace.fragments) cursor :=
    ⟨by simpa only [rowCharge,payload] using exactCharge.le,host⟩
  obtain ⟨u,saved⟩ := room.record (fun w _ => trace.append w)
  apply bind_at checked
  refine ⟨(out,true),u,?_,rfl,ok,progress,last,path⟩
  simp only [stagedGate, sealDecision, changed, ↓reduceIte, bindIO_apply, saved, afterDecision, pureIO_apply]

end Zcash.Runtime.Historical.BranchProbe.WorkerServed
