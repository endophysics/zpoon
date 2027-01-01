module

public import Zcash.Runtime.ReportSpoolProofs
public import Zcash.Runtime.ReportSeriesProofs
public import Zcash.Runtime.Historical.BranchProbe
import all Zcash.Runtime.ReportDocumentProofs
import all Zcash.Runtime.ReportSeries
import all Zcash.Runtime.Report
import all Zcash.Runtime.ReportRefinement
import all Zcash.Runtime.Historical.BranchProbe
import all Zcash.Runtime.Historical.BranchReport
import all Zcash.Runtime.Historical.WorkerPublication
import all Zcash.Runtime.Historical.SelectionProbe
import all Init.System.ST

public section
namespace Zcash.Runtime.Historical.BranchProbe.WorkerDocument

open WorkerPublication Zcash.Chain.Historical Zcash.Chain.Historical.Branch
open Zcash.Runtime.Report Zcash.Runtime.ReportRefinement
open Zcash.Validation.Historical (State)

/-- A trace names a deterministic production stream, not a choice of
field encodings. Its only constructor carries no caller-supplied bytes. -/
inductive RowTrace (series : Series) where
  | canonical

namespace RowTrace

def fragments {series} (_ : RowTrace series) : List ByteArray := series.fragments

theorem law {series} (trace : RowTrace series) (cursor) :
    FragmentLaw cursor series.document trace.fragments := series.law cursor

theorem append {series cursor prior} (trace : RowTrace series) (s : World) :
    DocumentAppend series.document cursor s prior (fragmentBytes trace.fragments) :=
  (trace.law _).documentAppend s

end RowTrace

abbrev AttemptTrace (context : AttemptContext) (c : Controller) (input : Candidate)
    (answer : Except Failure (Checked c input)) := RowTrace (attemptSeries context c input answer)

def AttemptTrace.canonical (context : AttemptContext) (c : Controller) (input : Candidate)
    (answer : Except Failure (Checked c input)) : AttemptTrace context c input answer := RowTrace.canonical

def attemptDocumentBytes (trace : AttemptTrace context c input answer) : Nat := fragmentBytes trace.fragments

theorem attemptDocument_fragments {context c input answer cursor} {trace : AttemptTrace context c input answer} :
    FragmentLaw cursor (attemptDocument context c input answer) trace.fragments := trace.law cursor

theorem attemptDocument_append {context c input answer cursor prior} {trace : AttemptTrace context c input answer}
    (s : World) : DocumentAppend (attemptDocument context c input answer) cursor s prior (attemptDocumentBytes trace) :=
  trace.append s

def decisionFields (o : Report.Outcome) (c : Controller) (reason : String) (extra : List (String × Series)) :
    List (String × Series) :=
  seriesFields (outcomeFields o) ++ [("kind", Series.value "decision"), ("reason", Series.value reason),
    ("selected", identitySeries o.invocation c)] ++ extra

abbrev StagedDecisionTrace (rows : List (String × Series)) := RowTrace (Series.object rows)

def StagedDecisionTrace.canonical (rows : List (String × Series)) : StagedDecisionTrace rows := RowTrace.canonical

def selectionDecisionFields (before : Controller) (outcome : String → Nat → Bool → Report.Outcome)
    (step : SelectionProbe.Transition) : List (String × Series) :=
  let proposed := (step.next.map (·.book.current)).getD before
  let revision := (step.next.map (·.book.revision)).getD 0
  let status := SelectionProbe.label step.status
  let result := outcome status step.progress step.committed
  let reason := if result.operation == some "workPublish" then status else (step.failure.map code).getD status
  decisionFields result proposed reason [("revision", Series.value revision), ("rank", Series.value step.rank)]

abbrev SelectionDecisionTrace (before : Controller) (outcome : String → Nat → Bool → Report.Outcome)
    (step : SelectionProbe.Transition) := StagedDecisionTrace (selectionDecisionFields before outcome step)

def SelectionDecisionTrace.canonical (before : Controller) (outcome : String → Nat → Bool → Report.Outcome)
    (step : SelectionProbe.Transition) : SelectionDecisionTrace before outcome step := RowTrace.canonical

theorem selectionEvidence_object {before selection op outcome step row}
    (chosen : selectionEvidence before selection op outcome step = some row) :
    row = (Series.object (selectionDecisionFields before outcome step)).document := by
  dsimp only [selectionEvidence] at chosen
  split at chosen
  · cases chosen
    rfl
  · contradiction

theorem selectionEvidence_append {before selection op outcome step row cursor prior}
    {trace : SelectionDecisionTrace before outcome step}
    (chosen : selectionEvidence before selection op outcome step = some row) (s : World) :
    DocumentAppend row cursor s prior (fragmentBytes trace.fragments) := by
  rw [selectionEvidence_object chosen]
  exact trace.append s

/-- The deterministic last-wins field set used by production. A cursor can
be supplied for individual reached nested serializers, but not for a
collector or for an already assembled body. -/
def reportFields (o : Report.Outcome) (generation : Nat) (publication attempts diagnostics : Document)
    (extra : List (String × Document)) : List (String × Document) :=
  uniqueFields (extra ++ [("status", (Series.value o.status).document), ("progress", (Series.value o.progress).document),
    ("generation", (Series.value generation).document), ("causeSchema", (Series.value (1 : Nat)).document),
    ("publication", publication), ("attempts", attempts),
    ("diagnostics", diagnostics)])

theorem reportDocument_locked {o generation publication attempts diagnostics body} {s t : World}
    {cursor : World → List ByteArray → Prop} {extra : List (String × Document)}
    {trace : ObjectTrace (reportFields o generation publication attempts diagnostics extra)}
    (read : cursor s trace.fragments → body s = .ok extra t ∧ cursor t trace.fragments)
    (leaves : trace.Leaves cursor) :
    LockedFragmentsAt (reportDocument o generation publication attempts diagnostics body) trace.fragments cursor s := by
  intro write reached callback
  obtain ⟨acquired,view⟩ := read reached
  obtain ⟨u,ran,done⟩ := (trace.object leaves).locked t write view callback
  exact ⟨u,by simpa only [reportDocument,reportFields,bindIO_apply,acquired] using ran,done⟩

/-- Ref operations of the emitter, the frozen body's *acquisition* (before
any traversal), and exact individual field serializers. Use `selectedBody_at`
to obtain acquisition for the production selector and
`SnapshotReadSupply.fragments` for the reached attempts field. -/
structure SelectedReplaySupply (o : Report.Outcome) (generation : Nat) (publication attempts diagnostics : Document)
    (body : IO (List (String × Document))) (width : Nat) (start : World) (fragments : List ByteArray)
    (sink : String → IO Unit) (ready : FrameReady) : Prop where
  operations :
    let plan : SelectedReport := ⟨o,width,reportDocument o generation publication attempts diagnostics body⟩
    ∃ beginBody view extra, ∃ trace : ObjectTrace (reportFields o generation publication attempts diagnostics extra),
      trace.fragments = fragments ∧ ReportReplayPrimitives plan start fragments sink ready beginBody view ∧
      let cursor := ReportReplayCursor plan fragments view
      (cursor beginBody fragments → ∃ t, body beginBody = .ok extra t ∧ cursor t fragments) ∧
      trace.Leaves cursor

theorem SelectedReplaySupply.available {o generation publication attempts diagnostics body width start fragments sink ready}
    (supply : SelectedReplaySupply o generation publication attempts diagnostics body width start fragments sink ready) :
    ReportReplayAvailable ⟨o,width,reportDocument o generation publication attempts diagnostics body⟩
      start fragments sink ready := by
  obtain ⟨beginBody,view,extra,trace,rfl,host,read,leaves⟩ := supply.operations
  apply host.available
  intro write reached callback
  obtain ⟨t,got,now⟩ := read reached
  exact reportDocument_locked (t := t) (fun _ => ⟨got,now⟩) leaves write reached callback

/-- The body observation reads the snapshot of this exact book if requested,
then reads the failed-attempt reference. Neither read traverses a document. -/
def selectedObservationFields (actor : Actor) (step : SelectionProbe.Transition)
    (full saved : Bool) (state : Document) : List (String × Document) :=
  let book := (actor.selection.map (·.book)).getD (Selection.start actor.controller ⟨.missing, 0, none⟩)
  let active := book.current.active.state
  let checked := if full then Series.arrayList book.tips (SelectionProbe.describe book) else Series.text "null"
  let scalars := [("status", Series.value (if !saved then "report" else SelectionProbe.label step.status)),
    ("rank", Series.value step.rank), ("generation", Series.value book.current.generation),
    ("revision", Series.value book.revision), ("height", Series.value active.height),
    ("tip", Series.value active.tip.displayHex), ("work", Series.value (toString active.chainWork)),
    ("progress", Series.value step.progress), ("checked", checked)]
  scalars.map (fun entry => (entry.1,entry.2.document)) ++ [("state", state)] ++
    (if !saved then [("failure", object [("stage", value "report"), ("reason", value "spool")])]
     else step.failure.toList.map (fun failure => ("failure", SelectionProbe.failureDetail failure)))

def selectedSnapshotRead (snapshot : State → IO Document) (actor : Actor) (full : Bool) : IO Document :=
  let book := (actor.selection.map (·.book)).getD (Selection.start actor.controller ⟨.missing, 0, none⟩)
  if full then snapshot book.current.active.state else pure (Series.text "null").document

/-- The actual actor's snapshot provider returns the deterministic stream
of the reached immutable book. Profile agreement discharges the only
runtime guard in the view. No traversal, allocation or sink is assumed. -/
def selectedState (actor : Actor) : State :=
  ((actor.selection.map (·.book)).getD (Selection.start actor.controller ⟨.missing, 0, none⟩)).current.active.state

def stateSeries (consensus : Lean.Json) (actor : Actor) (full : Bool) : Series :=
  let s := selectedState actor
  if full then historicalSeries consensus s s.utxos.size (coinsOf s) else Series.text "null"

theorem selectedSnapshot_from_book {initial : State} {consensus actor full} (s : World)
    (profile : full = true → (selectedState actor).profile = initial.profile) :
    selectedSnapshotRead (observeDocument initial consensus) actor full s =
      .ok (stateSeries consensus actor full).document s := by
  cases full with
  | false => simp only [selectedSnapshotRead,stateSeries,Bool.false_eq_true,ite_false,pureIO_apply]
  | true =>
    have same := profile rfl
    simp only [selectedSnapshotRead,observeDocument,ite_true,pureIO_apply,stateSeries,selectedState] at *
    congr 1
    funext write
    simp only [historicalDocument,same,decide_true,ite_true]

theorem selectedBody_at {snapshot actor context full step saved s u t state failed}
    (snapshotRead : selectedSnapshotRead snapshot actor full s = .ok state u)
    (failureRead : (context.failedAttempt.get : IO (Option Document)) u = .ok failed t) :
    selectedBody snapshot actor context full step saved s =
      .ok (selectedObservationFields actor step full saved state ++ failed.toList.map ("spoolFailure", ·)) t := by
  cases full
  · have read : (EST.Out.ok (Series.text "null").document s : EST.Out IO.Error IO.RealWorld Document) =
      .ok state u := snapshotRead
    have eq : state = (Series.text "null").document ∧ u = s := EST.Out.ok.inj read.symm
    obtain ⟨rfl,rfl⟩ := eq
    simp only [selectedBody,SelectionProbe.observation,selectedObservationFields,Bool.false_eq_true,ite_false,
      bindIO_apply,pureIO_apply,failureRead]
  · simp only [selectedSnapshotRead,ite_true] at snapshotRead
    simp only [selectedBody,SelectionProbe.observation,selectedObservationFields,ite_true,
      bindIO_apply,snapshotRead,pureIO_apply,failureRead]

/-- The selected non-file fields are production `Series`. The leaf carries
only the stream itself. No writes, collector, or traversal laws are premises.
Publication, diagnostics and the acknowledged prefix have reserved names. -/
inductive SelectedLeaf (spool : Attempts) (snapWorld snapNext : World) (attempts diagnostics : Document)
    (actor : Actor) (o : Report.Outcome) (pages : List ByteArray) :
    String → Document → List ByteArray → Prop
  | publication (committed : o.committed = true) :
      SelectedLeaf spool snapWorld snapNext attempts diagnostics actor o pages "publication"
        (actor.publication o) (identitySeries o.invocation actor.controller).fragments
  | attempts : SelectedLeaf spool snapWorld snapNext attempts diagnostics actor o pages "attempts"
      attempts (snapshotFragments pages [])
  | diagnostics (reads : SnapshotDiagnosticSupply spool snapWorld attempts diagnostics snapNext fragments) :
      SelectedLeaf spool snapWorld snapNext attempts diagnostics actor o pages "diagnostics" diagnostics fragments
  | ordinary (pub : name ≠ "publication") (att : name ≠ "attempts") (diag : name ≠ "diagnostics")
      (series : Series) :
      SelectedLeaf spool snapWorld snapNext attempts diagnostics actor o pages name series.document series.fragments

theorem SelectedLeaf.serialize {spool snapWorld snapNext attempts diagnostics actor o cursor name doc fragments ack pages}
    (read : FrozenRead spool snapWorld attempts diagnostics snapNext cursor ack pages)
    (leaf : SelectedLeaf spool snapWorld snapNext attempts diagnostics actor o pages name doc fragments) :
    FragmentLaw cursor doc fragments := by
  cases leaf with
  | publication committed =>
    simpa only [Actor.publication,committed,ite_true,WorkerPublication.identity] using
      (identitySeries o.invocation actor.controller).law cursor
  | attempts => exact read.supply.fragments
  | diagnostics reads => exact reads.fragments cursor
  | ordinary _ _ _ series => exact series.law cursor

/-- Production supply for the selected command. Acquisition has two
separate reached read premises. The top-level object, publication object,
acknowledged spool traversal and diagnostics object are all derived. -/
structure SelectedReplayReadSupply (spool : Attempts) (snapWorld snapNext : World) (attempts diagnostics : Document)
    (snapshot : State → IO Document) (updated : Actor) (context : AttemptContext) (full : Bool)
    (step : SelectionProbe.Transition) (saved : Bool) (o : Report.Outcome) (width : Nat)
    (start : World) (fragments : List ByteArray) (sink : String → IO Unit) (ready : FrameReady)
    (ack : List ByteArray) : Prop where
  cut : SnapshotAt spool snapWorld attempts diagnostics snapNext
  operations :
    let generation := updated.controller.generation
    let publication := updated.publication o
    let body := selectedBody snapshot updated context full step saved
    let plan : SelectedReport := ⟨o,width,reportDocument o generation publication attempts diagnostics body⟩
    ∃ beginBody view initial consensus pages,
      let state := stateSeries consensus updated full
      let extra := selectedObservationFields updated step full saved state.document ++ (none : Option Document).toList.map ("spoolFailure", ·)
      ∃ trace : ObjectTrace (reportFields o generation publication attempts diagnostics extra),
        trace.fragments = fragments ∧ ReportReplayPrimitives plan start fragments sink ready beginBody view ∧
        let cursor := ReportReplayCursor plan fragments view
        snapshot = observeDocument initial consensus ∧
        (full = true → (selectedState updated).profile = initial.profile) ∧
        (cursor beginBody fragments → ∃ v,
          (context.failedAttempt.get : IO (Option Document)) beginBody = .ok none v ∧ cursor v fragments) ∧
        FrozenRead spool snapWorld attempts diagnostics snapNext cursor ack pages ∧
        trace.LeavesWith (SelectedLeaf spool snapWorld snapNext attempts diagnostics updated o pages)

/-- The pages of this invocation denote exactly the acknowledged stream,
not another prefix of equal length. -/
theorem SelectedReplayReadSupply.readback
    {spool snapWorld snapNext attempts diagnostics snapshot updated context full step saved o width start fragments sink ready ack}
    (supply : SelectedReplayReadSupply spool snapWorld snapNext attempts diagnostics snapshot updated context full step
      saved o width start fragments sink ready ack) :
    ∃ cursor pages, FrozenRead spool snapWorld attempts diagnostics snapNext cursor ack pages := by
  obtain ⟨_,_,_,_,pages,_,_,_,_,_,_,file,_⟩ := supply.operations
  exact ⟨_,pages,file⟩

theorem SelectedReplayReadSupply.compose
    {spool snapWorld snapNext attempts diagnostics snapshot updated context full step saved o width start fragments sink ready ack}
    (supply : SelectedReplayReadSupply spool snapWorld snapNext attempts diagnostics snapshot updated context full step
      saved o width start fragments sink ready ack) :
    SelectedReplaySupply o updated.controller.generation (updated.publication o) attempts diagnostics
      (selectedBody snapshot updated context full step saved) width start fragments sink ready := by
  obtain ⟨beginBody,view,initial,consensus,pages,trace,eq,host,snapshotEq,profile,read,file,leaves⟩ := supply.operations
  subst snapshot
  refine ⟨⟨beginBody,view,_,trace,eq,host,?_,leaves.serialize (fun _ _ _ leaf => leaf.serialize file)⟩⟩
  intro reached
  obtain ⟨v,failure,now⟩ := read reached
  exact ⟨v,selectedBody_at (selectedSnapshot_from_book _ profile) failure,now⟩

theorem SelectedReplayReadSupply.available
    {spool snapWorld snapNext attempts diagnostics snapshot updated context full step saved o width start fragments sink ready ack}
    (supply : SelectedReplayReadSupply spool snapWorld snapNext attempts diagnostics snapshot updated context full step
      saved o width start fragments sink ready ack) :
    ReportReplayAvailable ⟨o,width,reportDocument o updated.controller.generation (updated.publication o)
      attempts diagnostics (selectedBody snapshot updated context full step saved)⟩ start fragments sink ready :=
  supply.compose.available

end Zcash.Runtime.Historical.BranchProbe.WorkerDocument
