module

public import Zcash.Runtime.Historical.BranchProbe
public import Zcash.Runtime.Historical.WorkerPublicationProofs
import all Zcash.Runtime.Historical.BranchProbe
import all Zcash.Runtime.Report
import all Zcash.Runtime.ReportRefinement
import all Init.System.ST

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.WorkerActor

open Zcash.Chain.Historical.Branch Zcash.Chain.Historical.Selection
open WorkerReplay WorkerPublication
open Zcash.Runtime.Report Zcash.Runtime.ReportRefinement
open Zcash.Validation.Historical (State)

/-- The selected frame's identity and state generation come from the stored
actor, not a separately supplied `SelectedInstall`. -/
@[no_expose] def plan (actor : Actor) (o : Report.Outcome) (width : Nat)
    (attempts diagnostics : Document) (body : IO (List (String × Document))) : SelectedReport :=
  ⟨o,width,reportDocument o (actor.installed o).controller.generation
    (actor.publication o) attempts diagnostics body⟩

/-- A successful real delivery performs both reference writes: the chosen
controller *before* any bytes, then delivery bookkeeping on that same actor.
The host need only service the frame, reference and output actions. -/
theorem present_at {sink} {ref : IO.Ref Actor} {actor : Actor} {o width attempts diagnostics body s stored sent t extent}
    (write : (ref.set (actor.installed o) : IO Unit) s = .ok () stored)
    (emitted : (emit sink o width (plan actor o width attempts diagnostics body).document : IO Extent) stored = .ok extent sent)
    (finish : (ref.set (actor.delivered o true) : IO Unit) sent = .ok () t) :
    present sink ref actor o width attempts diagnostics body s = .ok () t := by
  unfold present
  rw [bindIO_apply, installAndReport_after_install write]
  dsimp only [plan] at emitted
  simp only [catchIO_apply, bindIO_apply, discardIO_apply, emitted, pureIO_apply, finish]

/-- A refusal at the final decision is after private work, not an ordinary
validation error. It retires attempted generations and keeps the old records. -/
theorem decision_refused {persist : Document → IO Bool} {before proposed evidence s t}
    (failed : persist (evidence ()) s = .ok false t) :
    sealDecision persist before proposed true evidence s = .ok (afterDecision before proposed false,false) t ∧
      (afterDecision before proposed false).published.active = before.active ∧
      before.generation < (afterDecision before proposed false).published.generation ∧
      proposed.published.generation ≤ (afterDecision before proposed false).published.generation ∧
      (afterDecision before proposed false).failure = some .resource := by
  refine ⟨?_,rfl,(rollback_keeps before proposed.published).2.1,(rollback_keeps before proposed.published).2.2,rfl⟩
  simp only [sealDecision, ↓reduceIte, bindIO_apply, failed, pureIO_apply]

/-- An acknowledged final decision preserves the result, including the
ordered edge spine and generation. Only this gate licenses installation. -/
theorem decision_saved {spool} {failed : IO.Ref Bool} {before proposed evidence s u bytes}
    (healthy : (failed.get : IO Bool) s = .ok false u)
    (physical : MandatoryAppendAvailable spool (evidence ()) u bytes) :
    ∃ t, sealDecision (persistPublication spool failed) before proposed true evidence s = .ok (proposed,true) t := by
  obtain ⟨t,recorded⟩ := persistPublication_from_storage healthy physical
  exact ⟨t,by simp only [sealDecision, afterDecision, ↓reduceIte, bindIO_apply, recorded, pureIO_apply]⟩

/-- `step` cannot name an independently supplied state: it is evaluated on
the book from this exact successful `publishM` call. -/
theorem selection_stored {actor : Actor} {context : AttemptContext} {result : Result} {key : Ticket}
    (published : result.status = .published) :
    let step := publishTransition key result
    let chosen := selectedInstall actor.controller actor.selection step true
    let o := selectionOutcome context step chosen
    let installed := (actor.afterSelection step chosen).installed o
    let delivered := (actor.afterSelection step chosen).delivered o true
    o.committed = true ∧ installed.controller = result.book.current ∧
      installed.selection = some ⟨result.book,none⟩ ∧ delivered.controller = result.book.current ∧
      delivered.selection = some ⟨result.book,none⟩ ∧
      installed.latestPublication = WorkerPublication.identity context.invocation result.book.current ∧
      delivered.latestPublication = installed.latestPublication := by
  simp [publishTransition, selectedInstall, published, show (Status.published == Status.published) = true by rfl,
    Actor.afterSelection, Actor.installed,
    Actor.delivered, selectionOutcome, historicalOutcome, Actor.publication]

/-- A successful publication reaches a single evaluation of the command's
actual continuation. In particular *both* reference updates are for this
returned book; the `emit` argument also uses that book's generation. -/
def Presented (ref : IO.Ref Actor) (actor : Actor) (o : Report.Outcome) (width : Nat)
    (attempts diagnostics : Document) (body : IO (List (String × Document)))
    (sink : String → IO Unit) (s t : WorkerReplay.World) : Prop :=
  ∃ stored sent fragments,
    (ref.set (actor.installed o) : IO Unit) s = .ok () stored ∧
    (emit sink o width (plan actor o width attempts diagnostics body).document : IO Extent) stored =
      .ok (traceExtent (plan actor o width attempts diagnostics body) fragments) sent ∧
    (ref.set (actor.delivered o true) : IO Unit) sent = .ok () t

theorem Presented.ran {ref actor o width attempts diagnostics body sink s t}
    (run : Presented ref actor o width attempts diagnostics body sink s t) :
    present sink ref actor o width attempts diagnostics body s = .ok () t := by
  obtain ⟨_,_,_,store,emitted,finish⟩ := run
  exact present_at store emitted finish

/-- The selected evidence is part of the one sealed operation. In particular
an unavailable *decision* append after a successful private replay still
chooses a rollback, and does not erase the existing eligible set. -/
theorem late_refusal {actor : Actor} {run : SelectionProbe.Session}
    {context : AttemptContext} {spool failed} {select : IO SelectionProbe.Transition}
    {step row s u v} (session : actor.selection = some run)
    (reached : select s = .ok step u)
    (record : selectionEvidence actor.controller actor.selection context.operation
      (historicalOutcome context.invocation context.owner context.operation) step = some row)
    (denied : persistPublication spool failed row u = .ok false v) :
    let evidence := selectionEvidence actor.controller actor.selection context.operation
      (historicalOutcome context.invocation context.owner context.operation)
    let rollback := selectedInstall actor.controller actor.selection step false
    sealSelected spool failed select evidence s = .ok (step,false) v ∧
      rollback.controller.active = actor.controller.active ∧ rollback.committed = false ∧
      ∃ next, rollback.selection = some next ∧ next.saved = none ∧ next.book.tips = run.book.tips ∧
        next.book.notices = run.book.notices ∧ actor.controller.generation < next.book.current.generation := by
  refine ⟨?_,?_⟩
  · simp only [sealSelected, bindIO_apply, reached, record, denied, pureIO_apply]
  · rw [session]
    dsimp only [selectedInstall, Bool.false_eq_true, ↓reduceIte, Option.map, Option.getD, Bool.false_and]
    exact ⟨rfl,rfl,_,rfl,rfl,rfl,rfl,(rollback_keeps _ _).2.1⟩

/-- Finite service at one frozen cut. Read availability is for the
acknowledged spool prefix and selected observation, not an already completed
writer. The sink is required only at the calculated physical demand. -/
def SelectionOutput (sink : String → IO Unit) (snapshot : State → IO Document)
    (ref : IO.Ref Actor) (actor : Actor) (context : AttemptContext) (spool : Attempts)
    (width : Nat) (full : Bool) (step : SelectionProbe.Transition) (s : WorkerReplay.World)
    (ack : List ByteArray) : Prop :=
  let installed := selectedInstall actor.controller actor.selection step true
  let updated := actor.afterSelection step installed
  let o := selectionOutcome context step installed
  let body := selectedBody snapshot updated context full step true
  ∃ attempts diagnostics u stored fragments ready,
    (ref.set (updated.installed o) : IO Unit) u = .ok () stored ∧
    WorkerDocument.SelectedReplayReadSupply spool s u attempts diagnostics snapshot updated context full step true o
      width stored fragments sink ready ack ∧
    let report := plan updated o width attempts diagnostics body
    let extent := traceExtent report fragments
    FrameService sink (reportStorage o extent) ready ∧
      ∀ sent, (emit sink o width report.document : IO Extent) stored = .ok extent sent →
        ∃ t, (ref.set (updated.delivered o true) : IO Unit) sent = .ok () t

/-- Recorded real actor and output actions for the returned winner, including
the complete transferred book, retirement and identity in the final store. -/
def Delivered (sink : String → IO Unit) (snapshot : State → IO Document)
    (ref : IO.Ref Actor) (actor : Actor) (context : AttemptContext) (spool : Attempts)
    (width : Nat) (full : Bool) (key : Ticket) (result : Result) (s t : WorkerReplay.World) (ack : List ByteArray) : Prop :=
  let step := publishTransition key result
  let chosen := selectedInstall actor.controller actor.selection step true
  let updated := actor.afterSelection step chosen
  let o := selectionOutcome context step chosen
  let delivered := updated.delivered o true
  o.committed = true ∧ delivered.controller = result.book.current ∧
    delivered.selection = some ⟨result.book,none⟩ ∧
    delivered.latestPublication = WorkerPublication.identity context.invocation result.book.current ∧
    ∃ attempts diagnostics u, spool.snapshot s = .ok (attempts,diagnostics) u ∧
      (∃ cursor pages, FrozenRead spool s attempts diagnostics u cursor ack pages) ∧
      Presented ref updated o width attempts diagnostics (selectedBody snapshot updated context full step true) sink u t

theorem SelectionOutput.winner {sink snapshot ref actor context spool width full key} {result : Result} {s ack}
    (supply : SelectionOutput sink snapshot ref actor context spool width full (publishTransition key result) s ack)
    (published : result.status = .published) :
    At (presentSelected sink snapshot ref actor context spool width full (publishTransition key result,true)) s
      (fun _ t => Delivered sink snapshot ref actor context spool width full key result s t ack) := by
  let step := publishTransition key result
  let chosen := selectedInstall actor.controller actor.selection step true
  let updated := actor.afterSelection step chosen
  let o := selectionOutcome context step chosen
  let body := selectedBody snapshot updated context full step true
  obtain ⟨attempts,diagnostics,u,stored,fragments,ready,write,reads,host,mark⟩ := supply
  have access : ReportReplayAvailable (plan updated o width attempts diagnostics body) stored fragments sink ready := by
    have generation : (updated.installed o).controller.generation = updated.controller.generation := by
      unfold Actor.installed
      split <;> rfl
    unfold plan
    rw [generation]
    exact reads.available
  obtain ⟨sent,emitted⟩ := selectedReport_emit_derived access host ⟨le_rfl,le_rfl,le_rfl⟩
  obtain ⟨t,finish⟩ := mark sent emitted
  have presented : Presented ref updated o width attempts diagnostics body sink u t :=
    ⟨stored,sent,fragments,write,emitted,finish⟩
  obtain ⟨commit,_,_,controller,session,identity,last⟩ :=
    selection_stored (actor := actor) (context := context) (key := key) published
  have frozen := snapshot_at reads.cut
  refine ⟨(),t,?_,commit,controller,session,last.trans identity,attempts,diagnostics,u,frozen,reads.readback,presented⟩
  simp only [presentSelected, bindIO_apply, frozen]
  exact presented.ran

/-- Lift an occurrence-indexed source derivation without replacing its
postcondition. All monetary hypotheses attached to `result` in `meaning`
remain attached to the *same* result that produced the store and output. -/
theorem selectedCommand_served {sink snapshot} {ref : IO.Ref Actor} {actor : Actor} {context : AttemptContext}
    {spool failed width full select key s ack}
    {meaning : Result → WorkerReplay.World → Prop}
    (source : At (sealSelected spool failed select (selectionEvidence actor.controller actor.selection context.operation
      (historicalOutcome context.invocation context.owner context.operation))) s (fun sealed u =>
        ∃ result, sealed = (publishTransition key result,true) ∧ result.status = .published ∧ meaning result u))
    (service : ∀ result u, result.status = .published → meaning result u →
      sealSelected spool failed select (selectionEvidence actor.controller actor.selection context.operation
        (historicalOutcome context.invocation context.owner context.operation)) s =
        .ok (publishTransition key result,true) u →
      SelectionOutput sink snapshot ref actor context spool width full (publishTransition key result) u ack) :
    At (selectedCommand sink snapshot ref actor context spool failed width full select) s (fun _ t =>
      ∃ result u, result.status = .published ∧ meaning result u ∧
        Delivered sink snapshot ref actor context spool width full key result u t ack) := by
  obtain ⟨_,u,ran,result,rfl,published,meaning⟩ := source
  apply bind_at ran
  exact ((service result u published meaning ran).winner published).weaken (by
    intro _ _ delivered
    exact ⟨result,u,published,meaning,delivered⟩)

end Zcash.Runtime.Historical.BranchProbe.WorkerActor
