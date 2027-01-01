module

public import Zcash.Runtime.ReportSpoolProofs
public import Zcash.Runtime.Historical.BranchProbe
import all Zcash.Runtime.ReportDocumentProofs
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

/-- The exact fields of the runtime row. The equation below is definitional,
including the refused row and the checked row's local authorization. -/
def attemptFields (context : AttemptContext) (c : Controller) (input : Candidate)
    (answer : Except Failure (Checked c input)) : List (String × Document) :=
  let (status, reason, normalized, localAuthorization) := match answer with
    | .error e => ("refused", code e, text "null", text "null")
    | .ok ok => ("checked", "ok", Protocol.encodeReceiptsDocument ok.result.receipts,
        localAuthorizationDocument ok)
  attemptIdentity context c input ++ [("kind", value "attempt"), ("sourceHex", hex input.source.raw),
    ("supplied", Protocol.encodeReceiptsDocument input.receipts), ("normalized", normalized),
    ("localAuthorization", localAuthorization), ("status", value status), ("reason", value reason)]

abbrev AttemptTrace (context : AttemptContext) (c : Controller) (input : Candidate)
    (answer : Except Failure (Checked c input)) := ObjectTrace (attemptFields context c input answer)

def attemptDocumentBytes (trace : AttemptTrace context c input answer) : Nat := fragmentBytes trace.fragments

theorem attemptDocument_fragments {context c input answer cursor} {trace : AttemptTrace context c input answer}
    (leaves : trace.Leaves cursor) : FragmentLaw cursor (attemptDocument context c input answer) trace.fragments :=
  trace.object leaves

/-- The row's size is the sum of its literal field traces and JSON syntax,
not an assumed successful append or a count of the enclosing report. -/
theorem attemptDocument_append {context c input answer cursor prior} {trace : AttemptTrace context c input answer}
    (leaves : trace.Leaves (appendCursor cursor prior trace.fragments)) (s : World) :
    DocumentAppend (attemptDocument context c input answer) cursor s prior (attemptDocumentBytes trace) :=
  (attemptDocument_fragments leaves).documentAppend s

def identityFields (invocation : Nat) (c : Controller) : List (String × Document) :=
  [("invocation", value invocation), ("generation", value c.generation),
    ("height", value c.active.state.height), ("tip", value c.active.state.tip.displayHex),
    ("head", value (c.active.records.head?.map Edge.issued))]

abbrev IdentityTrace (invocation : Nat) (c : Controller) := ObjectTrace (identityFields invocation c)

theorem identity_fragments {invocation c cursor} {trace : IdentityTrace invocation c}
    (leaves : trace.Leaves cursor) : FragmentLaw cursor (identity invocation c) trace.fragments :=
  trace.object leaves

theorem identity_append {invocation c cursor prior} {trace : IdentityTrace invocation c}
    (leaves : trace.Leaves (appendCursor cursor prior trace.fragments)) (s : World) :
    DocumentAppend (identity invocation c) cursor s prior (fragmentBytes trace.fragments) :=
  (identity_fragments leaves).documentAppend s

def decisionFields (o : Report.Outcome) (c : Controller) (reason : String) (extra : List (String × Document)) :
    List (String × Document) :=
  fields (outcomeFields o) ++ [("kind", value "decision"), ("reason", value reason),
    ("selected", identity o.invocation c)] ++ extra

abbrev DecisionTrace (o : Report.Outcome) (c : Controller) (reason : String) (extra : List (String × Document)) :=
  ObjectTrace (decisionFields o c reason extra)

/-- The decision wrapper preserves the exact selected controller. Use
`identity_fragments` for its `selected` field, not a row-level leaf. -/
def selectionDecisionFields (before : Controller) (outcome : String → Nat → Bool → Report.Outcome)
    (step : SelectionProbe.Transition) : List (String × Document) :=
  let proposed := (step.next.map (·.book.current)).getD before
  let revision := (step.next.map (·.book.revision)).getD 0
  let status := SelectionProbe.label step.status
  decisionFields (outcome status step.progress step.committed) proposed ((step.failure.map code).getD status)
    [("revision", value revision), ("rank", value step.rank)]

abbrev SelectionDecisionTrace (before : Controller) (outcome : String → Nat → Bool → Report.Outcome)
    (step : SelectionProbe.Transition) := ObjectTrace (selectionDecisionFields before outcome step)

theorem selectionEvidence_object {before selection op outcome step row}
    (chosen : selectionEvidence before selection op outcome step = some row) :
    row = object (selectionDecisionFields before outcome step) := by
  dsimp only [selectionEvidence] at chosen
  split at chosen
  · cases chosen
    rfl
  · contradiction

theorem selectionEvidence_append {before selection op outcome step row cursor prior}
    {trace : SelectionDecisionTrace before outcome step}
    (chosen : selectionEvidence before selection op outcome step = some row)
    (leaves : trace.Leaves (appendCursor cursor prior trace.fragments)) (s : World) :
    DocumentAppend row cursor s prior (fragmentBytes trace.fragments) := by
  rw [selectionEvidence_object chosen]
  exact (trace.object leaves).documentAppend s

/-- The deterministic last-wins field set used by production. A cursor can
be supplied for individual reached nested serializers, but not for a
collector or for an already assembled body. -/
def reportFields (o : Report.Outcome) (generation : Nat) (publication attempts diagnostics : Document)
    (extra : List (String × Document)) : List (String × Document) :=
  uniqueFields (extra ++ [("status", value o.status), ("progress", value o.progress),
    ("generation", value generation), ("publication", publication), ("attempts", attempts),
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
  let checked := if full then array (fun emit => do for tip in book.tips do emit (SelectionProbe.describe book tip))
                 else text "null"
  [("status", value (if !saved then "report" else SelectionProbe.label step.status)), ("rank", value step.rank),
    ("generation", value book.current.generation), ("revision", value book.revision),
    ("height", value active.height), ("tip", value active.tip.displayHex),
    ("work", value (toString active.chainWork)), ("progress", value step.progress),
    ("checked", checked), ("state", state)] ++
    (if !saved then [("failure", object [("stage", value "report"), ("reason", value "spool")])]
     else step.failure.toList.map (fun failure => ("failure", SelectionProbe.failureDetail failure)))

def selectedSnapshotRead (snapshot : State → IO Document) (actor : Actor) (full : Bool) : IO Document :=
  let book := (actor.selection.map (·.book)).getD (Selection.start actor.controller ⟨.missing, 0, none⟩)
  if full then snapshot book.current.active.state else pure (text "null")

theorem selectedBody_at {snapshot actor context full step saved s u t state failed}
    (snapshotRead : selectedSnapshotRead snapshot actor full s = .ok state u)
    (failureRead : (context.failedAttempt.get : IO (Option Document)) u = .ok failed t) :
    selectedBody snapshot actor context full step saved s =
      .ok (selectedObservationFields actor step full saved state ++ failed.toList.map ("spoolFailure", ·)) t := by
  cases full
  · have read : (EST.Out.ok (text "null") s : EST.Out IO.Error IO.RealWorld Document) =
      .ok state u := snapshotRead
    have eq : state = text "null" ∧ u = s := EST.Out.ok.inj read.symm
    obtain ⟨rfl,rfl⟩ := eq
    simp only [selectedBody,SelectionProbe.observation,selectedObservationFields,Bool.false_eq_true,ite_false,
      bindIO_apply,pureIO_apply,failureRead]
  · simp only [selectedSnapshotRead,ite_true] at snapshotRead
    simp only [selectedBody,SelectionProbe.observation,selectedObservationFields,ite_true,
      bindIO_apply,snapshotRead,pureIO_apply,failureRead]

/-- The publication identity is an object of this controller's scalar
fields, or the literal null if the outcome did not commit. -/
def PublicationLeaf (actor : Actor) (o : Report.Outcome)
    (cursor : World → List ByteArray → Prop) (fragments : List ByteArray) : Prop :=
  if o.committed then
    ∃ trace : IdentityTrace o.invocation actor.controller, fragments = trace.fragments ∧ trace.Leaves cursor
  else fragments = ["null".toUTF8]

theorem PublicationLeaf.serialize {actor o cursor fragments} (leaf : PublicationLeaf actor o cursor fragments) :
    FragmentLaw cursor (actor.publication o) fragments := by
  by_cases committed : o.committed = true
  · simp only [PublicationLeaf,committed,ite_true] at leaf
    obtain ⟨trace,rfl,leaves⟩ := leaf
    simpa only [Actor.publication,committed,ite_true] using identity_fragments leaves
  · simp only [PublicationLeaf,committed] at leaf
    subst fragments
    simpa only [Actor.publication,committed,Bool.false_eq_true,ite_false] using FragmentLaw.text cursor "null"

/-- Special common fields must come from their subproducers, not a
field-sized axiom for the entire spool, diagnostics or publication. All
other leaf serializers are indexed by the exact reached field document. -/
inductive SelectedLeaf (spool : Attempts) (snapWorld snapNext : World) (attempts diagnostics : Document)
    (actor : Actor) (o : Report.Outcome) (cursor : World → List ByteArray → Prop) :
    String → Document → List ByteArray → Prop
  | publication (leaf : PublicationLeaf actor o cursor fragments) :
      SelectedLeaf spool snapWorld snapNext attempts diagnostics actor o cursor "publication"
        (actor.publication o) fragments
  | attempts (pages failed : List ByteArray)
      (reads : SnapshotReadSupply spool snapWorld attempts diagnostics snapNext cursor pages failed) :
      SelectedLeaf spool snapWorld snapNext attempts diagnostics actor o cursor "attempts"
        attempts (snapshotFragments pages failed)
  | diagnostics (reads : SnapshotDiagnosticSupply spool snapWorld attempts diagnostics snapNext cursor fragments) :
      SelectedLeaf spool snapWorld snapNext attempts diagnostics actor o cursor "diagnostics" diagnostics fragments
  | ordinary (pub : name ≠ "publication") (att : name ≠ "attempts") (diag : name ≠ "diagnostics")
      (leaf : FragmentLaw cursor doc fragments) :
      SelectedLeaf spool snapWorld snapNext attempts diagnostics actor o cursor name doc fragments

theorem SelectedLeaf.serialize {spool snapWorld snapNext attempts diagnostics actor o cursor name doc fragments}
    (leaf : SelectedLeaf spool snapWorld snapNext attempts diagnostics actor o cursor name doc fragments) :
    FragmentLaw cursor doc fragments := by
  cases leaf with
  | publication leaf => exact leaf.serialize
  | attempts _ _ reads => exact reads.fragments
  | diagnostics reads => exact reads.fragments
  | ordinary _ _ _ leaf => exact leaf

/-- Production supply for the selected command. Acquisition has two
separate reached read premises. The top-level object, publication object,
acknowledged spool traversal and diagnostics object are all derived. -/
structure SelectedReplayReadSupply (spool : Attempts) (snapWorld snapNext : World) (attempts diagnostics : Document)
    (snapshot : State → IO Document) (updated : Actor) (context : AttemptContext) (full : Bool)
    (step : SelectionProbe.Transition) (saved : Bool) (o : Report.Outcome) (width : Nat)
    (start : World) (fragments : List ByteArray) (sink : String → IO Unit) (ready : FrameReady) : Prop where
  cut : SnapshotAt spool snapWorld attempts diagnostics snapNext
  operations :
    let generation := updated.controller.generation
    let publication := updated.publication o
    let body := selectedBody snapshot updated context full step saved
    let plan : SelectedReport := ⟨o,width,reportDocument o generation publication attempts diagnostics body⟩
    ∃ beginBody view state failed,
      let extra := selectedObservationFields updated step full saved state ++ failed.toList.map ("spoolFailure", ·)
      ∃ trace : ObjectTrace (reportFields o generation publication attempts diagnostics extra),
        trace.fragments = fragments ∧ ReportReplayPrimitives plan start fragments sink ready beginBody view ∧
        let cursor := ReportReplayCursor plan fragments view
        (cursor beginBody fragments → ∃ u,
          selectedSnapshotRead snapshot updated full beginBody = .ok state u ∧ cursor u fragments ∧
          ∃ v, (context.failedAttempt.get : IO (Option Document)) u = .ok failed v ∧ cursor v fragments) ∧
        trace.LeavesWith (SelectedLeaf spool snapWorld snapNext attempts diagnostics updated o cursor)

theorem SelectedReplayReadSupply.compose
    {spool snapWorld snapNext attempts diagnostics snapshot updated context full step saved o width start fragments sink ready}
    (supply : SelectedReplayReadSupply spool snapWorld snapNext attempts diagnostics snapshot updated context full step
      saved o width start fragments sink ready) :
    SelectedReplaySupply o updated.controller.generation (updated.publication o) attempts diagnostics
      (selectedBody snapshot updated context full step saved) width start fragments sink ready := by
  obtain ⟨beginBody,view,state,failed,trace,eq,host,read,leaves⟩ := supply.operations
  refine ⟨⟨beginBody,view,_,trace,eq,host,?_,leaves.serialize (fun _ _ _ leaf => leaf.serialize)⟩⟩
  intro reached
  obtain ⟨u,observed,_,v,failure,now⟩ := read reached
  exact ⟨v,selectedBody_at observed failure,now⟩

theorem SelectedReplayReadSupply.available
    {spool snapWorld snapNext attempts diagnostics snapshot updated context full step saved o width start fragments sink ready}
    (supply : SelectedReplayReadSupply spool snapWorld snapNext attempts diagnostics snapshot updated context full step
      saved o width start fragments sink ready) :
    ReportReplayAvailable ⟨o,width,reportDocument o updated.controller.generation (updated.publication o)
      attempts diagnostics (selectedBody snapshot updated context full step saved)⟩ start fragments sink ready :=
  supply.compose.available

end Zcash.Runtime.Historical.BranchProbe.WorkerDocument
