module

public import Zcash.Runtime.NU8CapacityCheck
public import Zcash.Runtime.NU8CapacityReplay
public import Zcash.Experimental.NU8.Resources.Sufficiency
public import Zcash.Runtime.NU8BatchWire
import all Zcash.Runtime.NU8BatchWire
public import Zcash.Runtime.NU8Selection
import all Zcash.Runtime.NU8Selection
public import Zcash.Runtime.NU8ReportRefinement
public import Zcash.Experimental.NU8.Selection.LiveBook

@[expose] public section

namespace Zcash.Runtime.NU8Capacity
open Zcash.Experimental.NU8 Acceptance Resources.RouteCapacity
open Zcash.Chain.Historical
open Zcash.Validation.Historical hiding State

/-- The selected deployment, actual parent, original wire grammar and owner
coordinates. This domain has no transcript extent, request count, measured
peak, operational quota, or successful worker invocation. -/
structure SupportedSource (m : Meaning) (s : State) (generation : Nat) (raw : Branch.Input)
    (i : SourceHistory.Input) : Prop where
  original : Resources.Domain m s generation raw i
  configured : Configured s
  active : s.profile.consensus.activations.nu8.getD 0 ≤ s.height + 1
  generationABI : generation < 2 ^ 64
  faithful : Fidelity m s
  initialS : SaplingTreeValidation.InitialRootAgreement m.pedersen s.profile
  initialM : NoteTreeValidation.InitialRootAgreement m.sinsemilla

/-- Validity of the source occurrences is separate from representability and
from actual provider availability. The receipt time is independently eligible;
retry is on a freshly issued scope and does not change the original bytes. -/
structure SourceAllowed (m : Meaning) (s : State) (generation : Nat) (raw : Branch.Input)
    (i : SourceHistory.Input) (build : Authorization.PQ.Build) : Prop where
  replies : SourceReplies.Source m (scope s generation raw) (i.retained s) build
  time : Header.Eligible (scope s generation raw) i.block

/-- Structural demand of the plan-building work. This sums materialized
source script extents, reserves all preflight plans, and separately selects
space for the signing roots. It does not price Lean's allocator or GC. -/
def sourceWorkspace (i : SourceHistory.Input) : Vector :=
  let spent := (i.proposal.rows.map Resources.ResolutionCost.spentScriptBytes).sum
  let signed := (i.proposal.signatures.map Resources.ResolutionCost.signingBytes).sum
  let prepared := (i.flight.plan.items.map Resources.Capacity.reserve).sum
  workspace (2 * Resources.Capacity.arena i.flight.plan.items + spent + 3 * signed)
    (2 * prepared + spent + 3 * signed)

/-- Exact source coordinates are used for work and state. Individual wire
producers choose their own envelopes, including association echoes and
transport framing. This makes prices independent of whether the worker
later reaches a guard or stops at its first refused occurrence. -/
def need (m : Meaning) (s : State) (g : Nat) (raw : Branch.Input) (i : SourceHistory.Input) (wire : Wire) : Vector :=
  let q := scope s g raw
  schedule [attempt m q (some ((i.retained s).view q)), sourceWorkspace i, wire.vector]

theorem wire_covered {m s g raw i w h} (cover : Covers h (need m s g raw i w)) : Covers h w.vector :=
  cover.trans (schedule_member (by simp))

theorem workspace_covered {m s g raw i w h} (cover : Covers h (need m s g raw i w)) :
    Covers h (sourceWorkspace i) := cover.trans (schedule_member (by simp))

/-- The supported source determines the canonical cache extensions and
original proof demand without any executable success premise. -/
theorem SupportedSource.admitted {m s g raw i build} (d : SupportedSource m s g raw i)
    (allowed : SourceAllowed m s g raw i build) :
    ∃ trees mmr plan answers, SourceHistory.Canonical m s g raw i trees mmr ∧
      Admitted m (scope s g raw) (i.fill trees mmr) plan build answers :=
  d.original.facts.admitted allowed.replies d.configured d.active d.generationABI d.faithful d.initialS d.initialM

/-- Report extent computed by the immutable snapshot's reached encoding
schedule. The terminal LF record is included even though the emitted
high-water counters describe only the already sent prefix. -/
def reportExtent (o : NU8Report.Outcome) (measured : NU8Report.Extent) : Resources.RouteCapacity.Extent :=
  ⟨measured.wireBytes,NU8ReportRefinement.requiredFrameBytes o measured,measured.frames⟩

/-- Deleting an optional detail document does not delete the mandatory
attempt row. `selectedRows` accounts for the bytes of whichever document
is selected and includes the whole first attempted append on failure. -/
def attemptSpool (selectedRows : List Nat) : Vector
  | .attemptSpoolBytes => NU8ReportRefinement.requiredAttemptSpoolBytes selectedRows
  | .attemptSpoolEntries => selectedRows.length
  | _ => 0

theorem attempted_spool_storage {pre tail : List Nat} {first : Nat} {host : Vector}
    (room : Covers host (attemptSpool (pre ++ first :: tail))) :
    NU8ReportRefinement.requiredAttemptSpoolBytes (pre ++ [first]) ≤ host .attemptSpoolBytes := by
  apply Nat.le_trans (NU8ReportRefinement.requiredAttemptSpoolBytes_mono (pre ++ [first]) tail)
  simpa only [List.append_assoc,List.singleton_append,attemptSpool] using room .attemptSpoolBytes

/-- Compose with the shared worker publication boundary. A failed oversized
output, short pipe or incomplete report propagates the actual IO error
after the already prescribed publication. The command is not reissued. -/
theorem report_stopped {publish : IO α} {report : α → IO Unit} {s : World} {p : α → World → Prop}
    (source : At publish s p)
    (incomplete : ∀ a t, p a t → ∃ e u, report a t = .error e u) :
    ∃ a t e u, publish s = .ok a t ∧ p a t ∧
      NU8Report.publishThenReport publish report s = .error e u := by
  obtain ⟨a,t,ran,ha⟩ := source
  obtain ⟨e,u,error⟩ := incomplete a t ha
  exact ⟨a,t,e,u,ran,ha,NU8ReportRefinement.publishThenReport_output_error ran error⟩

namespace BatchSchedule
open Parallel.SpendBatch

private def groupAt (p : Parallel.Plan) (localAction localSapling : Bool)
    (slot : MixedShielded.Job × Nat) : Option (Group p) :=
  if (localAction && LocalActionCheck.covers slot.1) ||
      !(localSapling && slot.1.pool == .sapling) then
    (select p slot.2).filter Batch.eligible
  else none

/-- Only logical source occurrences create groups. Neither a split JSON
record nor a separately drained child process creates another opportunity. -/
@[no_expose] def groups (p : Parallel.Plan) (localAction localSapling : Bool) : List (Group p) :=
  p.shielded.zipIdx.filterMap (groupAt p localAction localSapling)

private theorem ordinary_group {p limits localSapling slot r}
    (h : NU8BatchWire.request p limits localSapling slot = .ok r) :
    r.group = groupAt p false localSapling slot := by
  obtain ⟨j,i⟩ := slot
  by_cases localOnly : (localSapling && j.pool == .sapling) = true
  · simp [NU8BatchWire.request,localOnly,pure,Except.pure] at h
    subst r
    simp [groupAt,localOnly]
  · cases sent : NU8RedJubjub.prepareRequest p.owner.session p.mixed limits i j with
    | error e => simp [NU8BatchWire.request,localOnly,sent,bind,Except.bind] at h
    | ok msg =>
      simp [NU8BatchWire.request,localOnly,sent,bind,Except.bind,pure,Except.pure] at h
      subst r
      simp [groupAt,localOnly]

private theorem local_group {p limits localSapling slot r}
    (h : NU8BatchWire.requestLocalAction p limits localSapling slot = .ok r) :
    r.group = groupAt p true localSapling slot := by
  by_cases covered : LocalActionCheck.covers slot.1 = true
  · simp [NU8BatchWire.requestLocalAction,covered] at h
    subst r
    simp [groupAt,covered]
  · exact (ordinary_group (by simpa [NU8BatchWire.requestLocalAction,covered] using h)).trans
      (by simp [groupAt,covered])

private theorem map_group {α β γ : Type} {build : α → Except String β}
    {expected : α → Option γ} {owned : β → Option γ}
    (atSlot : ∀ j r, build j = .ok r → owned r = expected j)
    {jobs : List α} {rows : List β} (same : jobs.mapM build = .ok rows) :
    rows.filterMap owned = jobs.filterMap expected := by
  induction jobs generalizing rows with
  | nil => cases same; rfl
  | cons j jobs ih =>
    cases first : build j with
    | error e => simp [List.mapM_cons,first,bind,Except.bind] at same
    | ok r =>
      cases tail : jobs.mapM build with
      | error e => simp [List.mapM_cons,first,tail,bind,Except.bind] at same
      | ok rest =>
        simp [List.mapM_cons,first,tail,bind,Except.bind,pure,Except.pure] at same
        subst rows
        simp only [List.filterMap_cons,atSlot j r first,ih tail]

@[no_expose] def ordinaryRequests (p : Parallel.Plan) (k : NU8MixedShieldedWire.Limits) (localSapling : Bool) :
    Except String (List (NU8BatchWire.Request p)) :=
  p.shielded.zipIdx.mapM (NU8BatchWire.request p k localSapling)

@[no_expose] def localRequests (p : Parallel.Plan) (k : NU8MixedShieldedWire.Limits) (localSapling : Bool) :
    Except String (List (NU8BatchWire.Request p)) :=
  p.shielded.zipIdx.mapM (NU8BatchWire.requestLocalAction p k localSapling)

theorem ordinary_groups {p limits localSapling rows}
    (h : ordinaryRequests p limits localSapling = .ok rows) :
    rows.filterMap NU8BatchWire.Request.group = groups p false localSapling :=
  map_group (fun _ _ => ordinary_group) h

theorem local_groups {p limits localSapling rows}
    (h : localRequests p limits localSapling = .ok rows) :
    rows.filterMap NU8BatchWire.Request.group = groups p true localSapling :=
  map_group (fun _ _ => local_group) h

end BatchSchedule

namespace Selection
open Lean Zcash.Experimental.NU8.Selection Zcash.Runtime.Historical

/-- The wrapper the real selector invokes, including the mandatory attempt
spool and deadline confirmation. The callback changes neither the result nor
the selected checker; it owns only that attempt's private diagnostics. -/
@[no_expose] def recordedValidators := @NU8Selection.observedValidators

@[no_expose] def decodeOwner : Json → Except String Owner := NU8Selection.readOwner

/-- A canonical publish command supplies only an owner, its saved ticket
owner, the observe bit and the caller's attempt budget. `tip`, work,
retained inputs and authorization evidence are not command fields. -/
structure PublishCommand (ss : NU8Selection.Session) (line : String) (key : Ticket)
    (budget : Nat) (full : Bool) where
  value : Json
  parsed : Json.parse line = .ok value
  canonical : value.compress = line
  shape : value.getObj?.toOption.map (·.size) = some 5
  owner : (value.getObjVal? "owner" >>= decodeOwner) = .ok (owner ss.book)
  op : value.getObjValAs? String "op" = .ok "publish"
  observe : value.getObjValAs? Bool "observe" = .ok full
  budgetField : value.getObjValAs? Nat "budget" = .ok budget
  saved : ss.saved = some key
  ticket : (value.getObjVal? "ticket" >>= decodeOwner) = .ok key.owner

/-- The CLI publication uses the actual saved key, exact derived edge
capacity and same recorded checker. The insufficient caller-capacity arm
does not consume the saved ticket or run any original suffix. -/
private theorem operate_publish {r ss line key budget full old p attempts memo action}
    (command : PublishCommand ss line key budget full) :
    NU8Selection.operate r ss line old p attempts id (fun _ => none) memo action =
      if key.owner = owner ss.book ∧ key.withinCapacity (ss.capacityFor key) = false then
        pure (ss, ⟨.blocked, some key.rank, 0, full,
          NU8Report.json (NU8Selection.cost key (ss.capacityFor key)), none, .publish false⟩)
      else do
        let result ← publishM
          (recordedValidators old p action attempts id (fun _ => none) memo (ss.book.current.generation + budget))
          ss.book key
        return NU8Selection.publishResponse ss key.rank full result := by
  cases h : command.value.getObj? with
  | error reason =>
    have shape := command.shape
    simp [h,Except.toOption] at shape
  | ok object =>
    have count : object.size = 5 := by simpa [h,Except.toOption] using command.shape
    have owns := command.owner
    have saved := command.ticket
    unfold decodeOwner at owns saved
    simp [NU8Selection.operate,command.parsed,command.canonical,h,count,owns,command.op,
      command.observe,command.budgetField,command.saved,saved,recordedValidators,NU8Selection.refusedPublication]

/-- Public observation of the exact result the CLI hands to its reporter,
without exposing the private response record that owns its document. -/
@[no_expose] def operated (r : NU8Prefix.Replay) (ss : NU8Selection.Session) (line : String)
    (old : BranchProbe.Providers) (p : NU8Acceptance.Providers) (attempts : NU8Report.Attempts)
    (memo : Option (IO.Ref ProtocolSinsemilla.Memo)) (action : Option NU8Acceptance.ActionCheck) :
    IO (NU8Selection.Session × Bool) := do
  let (next,response) ← NU8Selection.operate r ss line old p attempts id (fun _ => none) memo action
  return (next,response.publication.committed)

theorem operate_publish_covered {r ss line key budget full old p attempts memo action s} {live : World → Prop}
    (command : PublishCommand ss line key budget full)
    (room : key.withinCapacity (ss.capacityFor key) = true)
    (publish : At (publishM
      (recordedValidators old p action attempts id (fun _ => none) memo (ss.book.current.generation + budget))
      ss.book key) s (fun result t => live t ∧ result.status = .published)) :
    At (operated r ss line old p attempts memo action) s
      (fun result t => live t ∧ result.2 = true ∧ result.1.saved = none) := by
  have reached : At (NU8Selection.operate r ss line old p attempts id (fun _ => none) memo action) s
      (fun result t => live t ∧ result.2.publication.committed = true ∧ result.1.saved = none) := by
    simp only [operate_publish command,room,Bool.true_eq_false,and_false,↓reduceIte]
    apply publish.bind
    intro result t h
    exact At.pure ⟨h.1,by simp [NU8Selection.publishResponse,NU8Selection.PublicationEffect.committed,h.2],rfl⟩
  unfold operated
  apply reached.bind
  intro result t ⟨hl,committed,retired⟩
  exact At.pure ⟨hl,committed,retired⟩

/-- All eligibility and ancestry restrictions still come from the retained
book. These ceilings cover the selection's *actual* published suffix. -/
structure SupportedBook (m : Meaning) (root : Branch.Path) (paid : Parallel.SpendBatch.OwnedEntry → Prop)
    (book : Book) (tip : Tip) : Prop where
  history : LiveBook.Sound m root paid book
  nominated : nominate book = .ok tip
  live : LiveFrames book.current.session book.current.generation book.current.active
  sessionABI : book.current.session < 2 ^ 64
  generationABI : book.current.generation + (replacement book.current.active tip.path).length ≤ 2 ^ 64

theorem SupportedBook.generation {m root paid book tip} (d : SupportedBook m root paid book tip)
    {i : Nat} (reached : i < (replacement book.current.active tip.path).length) :
    book.current.generation + i < 2 ^ 64 := by
  have bound := d.generationABI
  omega

theorem capacity_default (session : NU8Selection.Session) (tip : Tip) (automatic : session.capacity = none) :
    (ticket session.book tip).withinCapacity (session.capacityFor (ticket session.book tip)) = true := by
  simp [NU8Selection.Session.capacityFor,automatic,Ticket.withinCapacity]

theorem capacity_supplied {session : NU8Selection.Session} {tip host room}
    (explicit : session.capacity = some room) (enough : Covers host (selectionReplay session.book tip))
    (selected : host .replayEdges ≤ room) :
    (ticket session.book tip).withinCapacity (session.capacityFor (ticket session.book tip)) = true := by
  simp only [NU8Selection.Session.capacityFor,explicit,Option.getD_some]
  exact (within_capacity_iff session.book tip _).2 (Nat.le_trans (enough .replayEdges) selected)

/-- Strengthen the actual adequate run with the selected source winner and
retained contenders, using its own reached calls and existing tie policy.
A conditional claim excludes bad batch observations only on the returned
winner and the original eligible set. This does not refund any issued ticket. -/
theorem published_source {m root paid book key} {v : Validators IO} {s : World}
    (prior : LiveBook.Sound m root paid book)
    (streamed : At (publishM v book key) s (fun result _ => result.status = .published))
    (laws : ∀ result t, publishM v book key s = .ok result t →
      ∀ call a w, LiveBook.PublishCall v book key s t call a w → call.Facts m paid) :
    At (publishM v book key) s (fun result _ => LiveBook.Sound m root paid result.book ∧
      (∀ e ∈ LiveBook.entries book result, paid e) ∧
      (¬ Parallel.SpendBatch.TranscriptBad ((LiveBook.entries book result).map Parallel.SpendBatch.OwnedEntry.observation) →
        LiveBook.Authorized m root book key result)) := by
  obtain ⟨result,t,ran,success⟩ := streamed
  obtain ⟨retained,after⟩ := LiveBook.publishIO prior ran (laws result t ran)
  exact ⟨result,t,ran,retained,after success⟩

/-- Cover includes the actual retained book and derived unwind/suffix
geometry as well as each source edge in its new parent context. A successful
return is forced by the prescribed source sequence and available local
effects, before receipt-level paid/batch claims are applied. -/
theorem publish_sufficient {m root paid book tip} {v : Validators IO} {s : World} {D : Type}
    {demand host} {edgeNeed : D → Vector} {permits : Controller → Request → D → Prop}
    {follows : ∀ c x, D → Checked c x → Prop} {live : World → Prop}
    (domain : SupportedBook m root paid book tip)
    (cover : Covers host (schedule [selectionStorage book, selectionReplay book tip,demand]))
    (source : ∀ base, rewind book.current.session book.current.generation book.current.active
        (handles book.current.active tip.path) = .ok base →
      Prescribed (@install) edgeNeed permits follows (fun out => Matches out.active tip.path)
        ⟨base,book.current.generation,book.current.session⟩ (replacement book.current.active tip.path) demand)
    (available : ∀ c x d s, permits c x d → live s → Covers host (edgeNeed d) → At (checkM v c x) s (fun r t =>
      live t ∧ ∃ ok, r = .ok ok ∧ follows c x d ok))
    (laws : ∀ result t, publishM v book (ticket book tip) s = .ok result t →
      ∀ call a w, LiveBook.PublishCall v book (ticket book tip) s t call a w → call.Facts m paid)
    (liveAt : live s) :
    At (publishM v book (ticket book tip)) s (fun result t => live t ∧ result.status = .published ∧
      Matches result.book.current.active tip.path ∧
      result.progress = (replacement book.current.active tip.path).length ∧
      LiveBook.Sound m root paid result.book ∧
      (∀ e ∈ LiveBook.entries book result, paid e) ∧
      (¬ Parallel.SpendBatch.TranscriptBad ((LiveBook.entries book result).map Parallel.SpendBatch.OwnedEntry.observation) →
        LiveBook.Authorized m root book (ticket book tip) result)) := by
  obtain ⟨base,cut⟩ := selected_rewind book tip domain.live
  have streamed := publish_complete (s := s) domain.nominated rfl cut (source base cut)
    (cover.trans (schedule_member (by simp))) available liveAt
  have certified := published_source domain.history (streamed.weaken fun _ _ h => h.2.1) laws
  exact (At.unique streamed certified).weaken (fun _ _ ⟨work,readback⟩ =>
    ⟨work.1,work.2.1,work.2.2.1,work.2.2.2.1,readback⟩)

end Selection
end Zcash.Runtime.NU8Capacity
