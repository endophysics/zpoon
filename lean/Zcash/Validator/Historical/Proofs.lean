-- Concrete historical theorems are opt-in, like the corresponding runtime.
import Zcash.Validator.Historical.FacadeSession
import Zcash.Runtime.Historical.LocalHistoryAssurance
import Zcash.Primitives.PHGR.VerifierLaws
import Zcash.Runtime.Historical.LocalHistoryGenesis
import Zcash.Runtime.Historical.LocalHistoryRetained
import Zcash.Runtime.Historical.WorkerExperimentalReservation
import Zcash.Runtime.Historical.RedJubjub.LocalCompleteness
import Zcash.Runtime.Historical.BranchBudget

namespace Zcash.Validator.Historical.Proofs

open Zcash.Chain.Historical Zcash.Chain.Historical.Branch
open Zcash.Runtime Zcash.Runtime.Historical Zcash.Runtime.Historical.BranchProbe
open Zcash.Validation.Historical Zcash.Validation.Historical.Ironwood
open WorkerReplay WorkerPublication WorkerAttempt WorkerAuthorization WorkerDocument
open Zcash.Runtime.Report
open Zcash.Runtime.ReportRefinement (fragmentBytes)
local macro "historical%" n:ident : term =>
  return Lean.mkIdent ((Lean.Name.num `_private.Zcash.Validator.Historical 0) ++
    `Zcash.Validator.Historical ++ n.getId.eraseMacroScopes)
local macro "unfoldHistorical " n:ident : tactic => do
  let id := Lean.mkIdent ((Lean.Name.num `_private.Zcash.Validator.Historical 0) ++
    `Zcash.Validator.Historical ++ n.getId.eraseMacroScopes)
  `(tactic| unfold $id:ident)
local notation "handleCell" => (historical% Handle.cell)
local notation "handleKey" => (historical% Handle.key)

local macro "sessionPrivate%" n:ident : term =>
  return Lean.mkIdent ((Lean.Name.num `_private.Zcash.Validator.Historical.FacadeSession 0) ++
    `Zcash.Validator.Historical.Proofs ++ n.getId)

abbrev parentController (i : Index) (path : Path) : Controller := ⟨path,i.generation⟩

def checkCommand (x : Submission) : SelectionProbe.Command :=
  .check x.rank (BranchProbe.LocalSource.candidate x.source) (some 1)

private def checkDecision (i : Index) (x : Submission) (path : Path) (ctx : AttemptContext)
    (ok : Checked (parentController i path) (BranchProbe.LocalSource.candidate x.source)) : List ByteArray :=
  (SelectionDecisionTrace.canonical i.book.current (historicalOutcome ctx.invocation ctx.owner ctx.operation)
    (TypedSelection.retained i.run x.rank ok)).fragments

/-- The measured source check requires reference/diagnostic access, one
issuance and physical storage at the two ordered cursors. The second row
uses the acknowledged first row's byte count. Neither checker nor append
success is assumed. The host need not construct a pending probe session. -/
def CheckHost (memory : Memory) (entry : World) (sdk : Deployment) (h : Handle) (i : Index) (x : Submission)
    (path : Path) (child : State) (source : Valid sdk path.state x.source child) : Prop :=
  ∀ s spool failed ctx t, CommandLock memory h entry s →
    Started s i.provider i.invocation [i.generation,i.revision] (checkCommand x) spool failed ctx t →
    ∀ selected : BranchProbe.LocalSource.StartupSelection sdk i.provider,
    let quote := LocalHistory.checkMeasurement (c := parentController i path) false selected source
    let rows := quote.rows ctx (checkDecision i x path ctx)
    let raw := BranchProbe.LocalSource.candidate x.source
    let attempt := AttemptTrace.canonical ctx (parentController i path) raw (.ok quote.checked)
    ∃ (live : LocalPhase → ReplayState) (job : Nat) (capacity : LocalDelivery.Capacity)
      (_ : LocalDelivery.Host i.provider live),
      (quote.need ctx (checkDecision i x path ctx)).Covers capacity ∧
      LocalLive (LocalDelivery.TreeFunded i.provider live) capacity.spool .ready (parentController i path)
        [raw] job 0 t ∧
      ∀ u, LocalDelivery.TreeFunded i.provider live (.checked raw) (parentController i path) [] (job+1) 0 u →
        (∃ cursor, RowHost spool failed u 0 (attemptDocumentBytes attempt) cursor) ∧
        ∀ v, persistPublication spool failed (attemptDocument ctx (parentController i path) raw (.ok quote.checked)) u = .ok true v →
          ∃ cursor, RowHost spool failed v (attemptDocumentBytes attempt) (fragmentBytes rows.decision) cursor

theorem checkedContext {h i x path} (received : ReceivedAt h i x path) :
    Selection.checkedAt i.book x.rank (BranchProbe.LocalSource.candidate x.source) =
      .ok (parentController i path, BranchProbe.LocalSource.candidate x.source) := by
  obtain ⟨original,registered,associated⟩ := received.registered
  simp [Selection.checkedAt, received.pending, registered, associated, received.parent,
    BranchProbe.LocalSource.candidate, pure, Except.pure]

private theorem newPathEvidence {sdk p root path input child gen}
    {ok : Checked ⟨path,gen⟩ (BranchProbe.LocalSource.candidate input)}
    (old : CheckedPath sdk p root path) (edge : Valid sdk path.state input child)
    (state : (Branch.install ok).active.state = child) (seen : Evidence p (recorded ok)) :
    CheckedPath sdk p root (Branch.install ok).active := by
  have suffix : Suffix path [recorded ok] (Branch.install ok).active := Suffix.next .here
  refine ⟨old.source.extend suffix ?_,?_⟩
  · intro e mem
    rcases List.mem_singleton.mp mem with rfl
    change Valid sdk path.state input (Branch.install ok).active.state
    rw [state]
    exact edge
  · intro e mem
    change e ∈ recorded ok :: path.records at mem
    rcases List.mem_cons.mp mem with rfl | inOld
    · exact seen
    · exact old.observed e inOld

private theorem checkRegistry {sdk p root i j rank path}
    (old : Registry sdk root i) (provider : j.provider = i.provider)
    (active : j.book.current.active = i.book.current.active)
    (records : j.book.tips = ⟨rank,path⟩ :: i.book.tips) (notices : j.book.notices = i.book.notices)
    (bounded : rank ≤ i.book.notices.length) (pending : Selection.findTip i.book rank = none)
    (checked : CheckedPath sdk p root path) (same : p = j.provider) : Registry sdk root j := by
  subst p
  have absent : ∀ t ∈ i.book.tips, t.rank ≠ rank := by
    intro tip hit eq
    exact (List.find?_eq_none.mp pending tip hit) (by simp [eq])
  refine ⟨old.invariant,old.work,?_,?_,?_,?_,?_⟩
  · rw [active,provider]; exact old.active
  · rw [records]
    intro tip member
    rcases List.mem_cons.mp member with rfl | hit
    · exact checked
    · rw [provider]; exact old.tips tip hit
  · rw [records,notices]
    intro tip member
    rcases List.mem_cons.mp member with rfl | hit
    · exact bounded
    · exact old.bounded tip hit
  · rw [records]
    intro a ha b hb rankEq
    rcases List.mem_cons.mp ha with rfl | ha <;> rcases List.mem_cons.mp hb with rfl | hb
    · rfl
    · exact False.elim (absent b hb rankEq.symm)
    · exact False.elim (absent a ha rankEq)
    · exact old.unique a ha b hb rankEq
  · rw [notices]; exact old.noticeRanks

/-- One successful private extension of a represented parent, with source
and local proof inventory attached to the same journal head. -/
def ValidatedAt (memory : Memory) (sdk : Deployment) (root : State) (h : Handle)
    (i j : Index) (x : Submission) (path : Path) (child : State) (retained : Retained) (t : World) : Prop :=
  ∃ edge nextPath,
    retained.rank = x.rank ∧ retained.parent = some x.parent ∧ retained.source = some x.source ∧
    retained.state = child ∧ j.state = i.state ∧ LiveAt memory sdk root h j t ∧
    RetainedAt h j retained nextPath ∧ nextPath.records = edge :: path.records ∧ edge.before = path.state ∧
    edge.source = x.source ∧ edge.after = child ∧ Evidence j.provider edge ∧
      j.provider.wireJobs (edge.result.receipts.map (·.job)) = [] ∧
      j.book.current.active = i.book.current.active ∧ j.book.tips = ⟨x.rank,nextPath⟩ :: i.book.tips ∧
      j.book.notices = i.book.notices ∧ Valid sdk path.state x.source child ∧
      j.run.saved = i.run.saved ∧ j.generation = i.generation + 1 ∧ j.revision = i.revision + 1 ∧
      ∃ delivery, ReportedAt i j (checkCommand x) false 0 delivery

/-- `validate` accepts the exact submission produced by `receive_complete`.
The returned opaque contender identifies the original, its retained parent
and source successor. Proof evidence is for its exact stored journal head;
no step of checking installs it as the public chain. -/
theorem validate_complete_coordinates {memory sdk root h i s x path child}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (source : Valid sdk path.state x.source child)
    (host : CheckHost memory s sdk h i x path child source)
    (finalize : Finalize memory s h i (checkCommand x)) :
    At (validate h x) s (fun out t => ∃ retained j,
      out = .ok retained ∧ ValidatedAt memory sdk root h i j x path child retained t ∧ j.rank = i.rank) := by
  obtain ⟨live,cell,coordinates,session,controller⟩ := current.storage
  obtain ⟨selected⟩ := current.selection
  have provider : i.provider = RawLive.provider live := congrArg Index.provider coordinates
  have invocation : i.invocation = RawLive.invocation live := congrArg Index.invocation coordinates
  let cmd := checkCommand x
  let post := fun (out : Except Error Retained) (t : World) => ∃ retained j edge nextPath,
      out = .ok retained ∧ retained.rank = x.rank ∧ retained.parent = some x.parent ∧
      retained.source = some x.source ∧ retained.state = child ∧ j.state = i.state ∧
      LiveAt memory sdk root h j t ∧ RetainedAt h j retained nextPath ∧
      nextPath.records = edge :: path.records ∧ edge.before = path.state ∧ edge.source = x.source ∧
      edge.after = child ∧ Evidence j.provider edge ∧ j.provider.wireJobs (edge.result.receipts.map (·.job)) = [] ∧
      j.book.current.active = i.book.current.active ∧ j.book.tips = ⟨x.rank,nextPath⟩ :: i.book.tips ∧
      j.book.notices = i.book.notices ∧ Valid sdk path.state x.source child ∧
      j.rank = i.rank ∧ j.run.saved = i.run.saved ∧ j.generation = i.generation + 1 ∧ j.revision = i.revision + 1 ∧
      ∃ delivery, ReportedAt i j (checkCommand x) false 0 delivery
  suffices composed : At (validate h x) s post by
    refine composed.weaken ?_
    rintro _ _ ⟨r,j,edge,nextPath,ret,rank,parent,original,state,stable,live,kept,spine,before,bytes,
      after,seen,wire,active,tips,notices,source,rankKept,saved,generation,revision,report⟩
    exact ⟨r,j,ret,⟨edge,nextPath,rank,parent,original,state,stable,live,kept,spine,before,bytes,
      after,seen,wire,active,tips,notices,source,saved,generation,revision,report⟩,rankKept⟩
  unfold validate
  unfoldHistorical checkInput
  refine (withLive_entry (post := fun out _ t => post out t) cell session ?_).weaken ?_
  · intro u lock ready
    obtain ⟨v,key,transfer⟩ := memory.sameKey (handleKey h) ready
    have owned : (historical% owns) h i.book x u = .ok true v := by
      unfoldHistorical owns
      have ptr : ((handleKey h).ptrEq ((historical% Submission.key) x) : IO Bool) u = .ok true v := by
        rw [received.key]; exact lifted key
      simp only [received.generation,received.revision,bindIO,EST.bind,ptr,beq_self_eq_true,
        Index.generation,Index.revision,pureIO,Bool.and_self]
    apply bind_at owned
    simp only [↓reduceIte,List.isEmpty_nil,Bool.not_true]
    unfoldHistorical checked
    let meaning := fun (pair : RawLive × Except Error Retained) =>
      ∃ j r edge nextPath, pair.2 = .ok r ∧ r.rank = x.rank ∧ r.parent = some x.parent ∧
      r.source = some x.source ∧ r.state = child ∧ j.state = i.state ∧ SelectedAt j pair.1 ∧
      Nonempty (BranchProbe.LocalSource.StartupSelection sdk j.provider) ∧ Registry sdk root j ∧
      RetainedAt h j r nextPath ∧ nextPath.records = edge :: path.records ∧ edge.before = path.state ∧
      edge.source = x.source ∧ edge.after = child ∧ Evidence j.provider edge ∧
      j.provider.wireJobs (edge.result.receipts.map (·.job)) = [] ∧
      j.book.current.active = i.book.current.active ∧ j.book.tips = ⟨x.rank,nextPath⟩ :: i.book.tips ∧
      j.book.notices = i.book.notices ∧ j.rank = i.rank ∧
      j.run.saved = i.run.saved ∧ j.generation = i.generation + 1 ∧ j.revision = i.revision + 1 ∧
      ∃ delivery, ReportedAt i j (checkCommand x) false 0 delivery
    have ran := perform_at (m := (handleCell h).mutex) (post := meaning) (memory.available_of transfer ready)
      controller (command := cmd)
      (answer := fun _ selected step saved _ =>
        if saved then (historical% checkResult) h x 1 selected step
        else .error (.operational .spool "mandatory spool"))
      (fun spool failed ctx t started => ?_)
    · refine ran.weaken ?_
      rintro ⟨after,out⟩ _ ⟨held,j,r,edge,nextPath,ret,rank,parent,original,state,stable,selection,certificate,
        registry,retained,spine,before,bytes,childAt,seen,wire,active,tips,notices,rankKept,saved,generation,revision,reported⟩
      exact ⟨held,fun _ stored _ => ⟨r,j,edge,nextPath,ret,rank,parent,original,state,stable,
        (sessionPrivate% LiveAt.mk) ⟨after,stored,selection⟩ certificate registry,retained,spine,before,bytes,childAt,seen,wire,
        active,tips,notices,source,rankKept,saved,generation,revision,reported⟩⟩
    · have physical : Started v i.provider i.invocation [i.generation,i.revision] cmd spool failed ctx t := by
        simpa only [provider,invocation] using started
      have atLock := lock.compared key transfer
      obtain ⟨services,job,capacity,refs,funded,initial,spooling⟩ := host v spool failed ctx t atLock physical selected
      let quote := LocalHistory.checkMeasurement (c := parentController i path) false selected source
      obtain ⟨_,u,attempt,eq,ready,state,_,wire,observed,fit,_⟩ := LocalHistory.one_attempt selected refs quote
        funded initial (Nat.lt_succ_self _)
      rw [eq] at attempt
      obtain ⟨⟨cursor,first⟩,second⟩ := spooling u ready
      have fits : charge (attemptDocumentBytes (AttemptTrace.canonical ctx (parentController i path)
          (BranchProbe.LocalSource.candidate x.source) (.ok quote.checked)))
          (fragmentBytes (checkDecision i x path ctx quote.checked)) ≤ capacity.spool := by
        let firstBytes := attemptDocumentBytes (AttemptTrace.canonical ctx (parentController i path)
          (BranchProbe.LocalSource.candidate x.source) (.ok quote.checked))
        have firstCharge : charge 0 firstBytes = firstBytes := by simp [charge,separatorBytes]
        change charge (charge 0 firstBytes) _ ≤ capacity.spool at fit
        rwa [firstCharge] at fit
      have put : TypedSelection.CheckStorage ctx spool failed i.run x.rank quote.checked u capacity.spool := by
        refine ⟨⟨cursor,?_,first⟩,?_⟩
        · simp only [charge,separatorBytes,↓reduceIte,Nat.zero_add]
          exact (Nat.le_add_right _ _).trans fits
        · intro w stored
          obtain ⟨atCursor,physical⟩ := second w stored
          exact ⟨atCursor,fits,physical⟩
      obtain ⟨w,sealed⟩ := TypedSelection.checked_at (budget := some 1) (checkedContext received) attempt put
      let step := TypedSelection.retained i.run x.rank quote.checked
      let nextPath := (Branch.install quote.checked).active
      let edge := recorded quote.checked
      let next : SelectionProbe.Session := {i.run with book := {i.book with
        current := Branch.retire i.book.current, revision := i.revision + 1,
        tips := ⟨x.rank,nextPath⟩ :: i.book.tips}}
      obtain ⟨output,service⟩ := finalize v spool failed ctx t
        (SelectedLock.compared cell ⟨coordinates,session,controller⟩ lock key transfer)
        physical (step,true) w sealed
      let after := finishCommand live cmd ctx step true output
      let j := indexOf after next
      have sameProvider : j.provider = i.provider := provider.symm
      have coords := finishCoordinates (command := cmd) (context := ctx) (output := output)
        (acknowledgedSelection (live := live) (show step.next = some next from rfl))
      have hit : Selection.findTip j.book x.rank = some ⟨x.rank,nextPath⟩ := by
        simp [j,indexOf,next,Selection.findTip]
      have parentEq : (j.book.notices.lookup x.rank).map (·.parent) = some x.parent := by
        change (i.book.notices.lookup x.rank).map (·.parent) = _
        obtain ⟨_,registered,_⟩ := received.registered
        rw [registered]; rfl
      let r : Retained := (historical% Retained.mk) (handleKey h) x.rank nextPath.state (some x.source) (some x.parent)
      have readBack : (historical% atRank) h j.book x.rank = .ok r := by
        unfoldHistorical atRank
        simp [hit,parentEq,r,pure,Except.pure,nextPath,Branch.install,BranchProbe.LocalSource.candidate]
      have checked := newPathEvidence (current.registry.tips _ (findTip_member received.parent)) source state observed
      have reg := checkRegistry current.registry sameProvider rfl rfl rfl received.position received.pending checked sameProvider.symm
      obtain ⟨_,_,_,_,_,_,contextEq⟩ := physical.allocated
      have report := finishReported (show SelectedAt i live from ⟨coordinates,session,controller⟩) coords
        (congrArg AttemptContext.operation contextEq) (congrArg AttemptContext.invocation contextEq)
      refine ⟨(step,true),w,?_,output,service,next,rfl,j,r,edge,nextPath,?_,rfl,rfl,rfl,state,rfl,coords,
        sameProvider.symm ▸ current.selection,reg,(sessionPrivate% RetainedAt.mk) rfl hit rfl rfl parentEq.symm,
        rfl,rfl,rfl,state,sameProvider.symm ▸ observed,sameProvider.symm ▸ wire,rfl,rfl,rfl,
        (congrArg Index.rank coordinates).symm,rfl,rfl,rfl,outputDelivery output,report⟩
      · simpa only [provider,cmd,checkCommand,step] using sealed
      · change (historical% checkResult) h x 1 next step = .ok r
        unfoldHistorical checkResult
        exact readBack
  · rintro _ _ ⟨_,_,cert⟩
    exact cert

theorem validate_complete {memory sdk root h i s x path child}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (source : Valid sdk path.state x.source child)
    (host : CheckHost memory s sdk h i x path child source)
    (finalize : Finalize memory s h i (checkCommand x)) :
    At (validate h x) s (fun out t => ∃ retained j,
      out = .ok retained ∧ ValidatedAt memory sdk root h i j x path child retained t) :=
  (validate_complete_coordinates current received source host finalize).weaken
    (by rintro _ _ ⟨r,j,out,validated,_⟩; exact ⟨r,j,out,validated⟩)

theorem retainedSource {sdk root i} (history : Registry sdk root i) :
    LocalHistory.RetainedSource sdk i.provider root i.book where
  rootInvariant := history.invariant
  rootWork := history.work
  incumbent := history.active.source
  contenders t mem := by
    have path := history.tips t (List.mem_filter.mp mem).1
    exact ⟨path.source,fun e h => (path.observed e h).1⟩

def publicationCommand (i : Index) (winner : Selection.Tip) : SelectionProbe.Command :=
  .publish (Selection.ticket i.book winner) none

/-- Resource reservation from the actual checked comparison set and the
source-measured replacement, including the final mandatory decision. The
storage premises are about reached physical cursors, not a successful vote,
check, replay, append, install or delivery. -/
def PublishReplayHost (memory : Memory) (entry : World) (sdk : Deployment) (root : State) (h : Handle)
    (i : Index) (winner : Selection.Tip) (history : Registry sdk root i)
    (chosen : Selection.nominate i.book = .ok winner)
    (decision : AttemptContext → Report.Attempts → IO.Ref Bool → World → SelectionProbe.Transition →
      Nat → Nat → Prop) : Prop :=
  ∀ s spool failed ctx t, CommandLock memory h entry s →
    Started s i.provider i.invocation [i.generation,i.revision] (publicationCommand i winner) spool failed ctx t →
    ∀ selected : BranchProbe.LocalSource.StartupSelection sdk i.provider,
    let quote := LocalHistory.retainedMeasurement ctx false selected (retainedSource history) chosen
    ∃ (live : LocalPhase → ReplayState) (job : Nat) (capacity : LocalDelivery.Capacity)
      (_ : LocalDelivery.Host i.provider live),
      LocalDelivery.TreeFunded i.provider live .ready ⟨quote.base,i.generation⟩
        (Selection.replacement i.book winner) job 0 t ∧
      (Selection.replacement i.book winner).length ≤ WorkerResources.availableJobs HistoryStaged.jobBound job ∧
      (quote.need 0).Covers capacity ∧
      LocalHistory.QuotedStorage i.provider live ctx spool failed capacity.spool
        (attemptWith i.provider (i.generation + (Selection.replacement i.book winner).length)
          (configured i.provider false true)) ∧
      ∀ u, LocalDelivery.TreeFunded i.provider live .ready
        ((ReplayOrigin.selected i.book winner job 0 t).terminal quote.result.book.current.active) []
        (job + (Selection.replacement i.book winner).length) (quote.rows.attempts.foldl rowCharge 0) u →
      decision ctx spool failed u (publishTransition (Selection.ticket i.book winner) quote.result)
        (quote.rows.attempts.foldl rowCharge 0) (fragmentBytes quote.rows.decision)

abbrev PublishHost (memory : Memory) (entry : World) (sdk : Deployment) (root : State) (h : Handle)
    (i : Index) (winner : Selection.Tip) (history : Registry sdk root i)
    (chosen : Selection.nominate i.book = .ok winner) : Prop :=
  PublishReplayHost memory entry sdk root h i winner history chosen
    (fun _ spool failed u _ bytes extent => ∃ cursor, RowHost spool failed u bytes extent cursor)

private theorem rewind_keeps {generation : Nat} {path base : Path} {keys : List Branch.Handle}
    (cut : Branch.rewind generation path keys = .ok base) :
    ∀ e ∈ base.records, e ∈ path.records := by
  induction keys generalizing path with
  | nil =>
    have eq : path = base := Except.ok.inj cut
    subst path
    exact fun _ mem => mem
  | cons key more ih =>
    cases h : Branch.undo generation path key with
    | error err => simp [Branch.rewind,h] at cut
    | ok parent =>
      have keeps := ih (path := parent) (by simpa only [Branch.rewind,h] using cut)
      have undone : ∀ e ∈ parent.records, e ∈ path.records := by
        unfold Branch.undo at h
        split at h
        · cases h
        · rename_i edge tail records
          split at h
          · cases h
            rw [records]
            exact fun e mem => List.mem_cons_of_mem _ mem
          · cases h
      exact fun _ mem => undone _ (keeps _ mem)

/-- The measured private replay and the acknowledged selection start in
the same world with the same context. Output cannot change this witness. -/
def PublishedReplay (i j : Index) (winner : Selection.Tip) : Prop :=
  ∃ (ctx : AttemptContext) (spool : Report.Attempts) (failed : IO.Ref Bool) (chosen : Selection.Result)
    (entry picked sealed : World),
    ctx.invocation = i.invocation ∧ chosen.status = .published ∧ chosen.book = j.book ∧
    chosen.progress = (Selection.replacement i.book winner).length ∧
    chooseRetained i.provider (configured i.provider false false) (persistAttempt ctx spool failed)
      (i.generation + (Selection.replacement i.book winner).length) i.book (Selection.ticket i.book winner)
      entry = .ok chosen picked ∧
    TypedSelection.runSealed i.provider ctx spool failed i.run (publicationCommand i winner) entry =
      .ok (publishTransition (Selection.ticket i.book winner) chosen,true) sealed

/-- This is the reached replay premise of `LocalHistory.opened_of_publication`.
The caller still supplies the chosen openings, certified cut, and extraction
and security hypotheses. -/
theorem PublishedReplay.forOpenings {i j winner} (replay : PublishedReplay i j winner) :
    ∃ (ctx : AttemptContext) (spool : Report.Attempts) (failed : IO.Ref Bool) (chosen : Selection.Result),
      ctx.invocation = i.invocation ∧ chosen.book = j.book ∧ chosen.status = .published ∧
      Returned (chooseRetained i.provider (configured i.provider false false) (persistAttempt ctx spool failed)
        (i.generation + (Selection.replacement i.book winner).length) i.book (Selection.ticket i.book winner)) chosen := by
  obtain ⟨ctx,spool,failed,chosen,entry,picked,_,invocation,published,book,_,actual,_⟩ := replay
  exact ⟨ctx,spool,failed,chosen,invocation,book,published,entry,picked,actual⟩

/-- Publication guarantees on the exact returned observation and the
newly installed (not the formerly retained) state. Replayed occurrences
retain the original source order and get fresh observed edge evidence. -/
structure InstalledAt (i j : Index) (winner : Selection.Tip) (result : Publication) : Prop where
  committed : result.committed = true
  refusal : result.refusal = none
  progress : result.progress = (Selection.replacement i.book winner).length
  observation : result.installed = j.observation
  report : ReportedAt i j (publicationCommand i winner) true result.progress result.delivery
  installedState : result.installed.state = j.state
  installedRank : result.installed.rank = winner.rank
  indexRank : j.rank = winner.rank
  installedGeneration : result.installed.generation = j.generation
  installedRevision : result.installed.revision = j.revision
  generation : i.generation < j.generation
  matched : Selection.Matches j.book.current.active winner.path
  greatest : Selection.Greatest i.book.tips i.book.limits i.book.current.active winner
  invariant : StateInvariant j.state
  fresh : ∃ base edges, Branch.rewind i.generation i.book.current.active (Selection.handles i.book winner) = .ok base ∧
    Suffix base edges j.book.current.active ∧
    edges.map Edge.source = (Selection.replacement i.book winner).map Candidate.source ∧
    ∀ edge ∈ edges, Evidence j.provider edge
  replay : PublishedReplay i j winner
  noTicket : j.run.saved = none

section Openings
open Zcash.Chain.Historical.Monetary Zcash.Primitives Zcash.Pools.Sprout.Statement

private abbrev Concrete := WorkerLocalExecution.interpretations

/-- Eliminate an actual installed-and-reported replay into the independently
chosen opening family. `result.delivery` is irrelevant to the exact replay
witness; complete and incomplete reports use the same theorem. -/
theorem InstalledAt.opened {i j winner result sdk base primitives notes witnesses subsequent keys
    priorEdges priorInventory native circuit initialSprout cutOpenings incumbentSprout}
    (installed : InstalledAt i j winner result)
    (selected : BranchProbe.LocalSelection LocalDecision.check (.local sdk) i.provider)
    (keysSelected : i.provider.localSapling = some keys)
    (cut : CertifiedCut Concrete primitives base notes witnesses)
    (incumbent : ExtractedSuffix Concrete primitives (cutAuthority notes witnesses subsequent)
      base (Inventory.initial notes) i.book.current.active priorEdges priorInventory)
    (old : ∀ block ∈ incumbent.trace, ReplaySelected block.selected)
    (before : RetainedProofs Concrete LocalDecision.check .fullLocal i.provider.localSapling i.book.current.active)
    (contenders : ∀ tip ∈ Selection.eligible i.book,
      RetainedProofs Concrete LocalDecision.check .fullLocal i.provider.localSapling tip.path)
    (withinCut : i.book.current.active.records.length - (Selection.ticket i.book winner).ancestor ≤ priorEdges.length)
    (extract : ∀ chosen : Selection.Result, ∀ e,
      ReplayScope i.book (Selection.ticket i.book winner) chosen e → FullLocalOpeningSecurity keys primitives e)
    (family : ∀ chosen, ExtractionChoice Concrete primitives (FullLocalReplay (extract chosen)))
    (security : ∀ chosen e, ReplayScope i.book (Selection.ticket i.book winner) chosen e →
      ReplayEdgeSecurity cut incumbent (Selection.ticket i.book winner) chosen (family chosen) e)
    {ctx : SproutInventoryContext Concrete i.provider.script native circuit Ed25519.concreteSha512 i.book.current.active}
    (sprout : SproutInventory.History ctx base initialSprout cutOpenings i.book.current.active incumbentSprout)
    (sproutExtract : ∀ chosen : Selection.Result, ∀ {a b}
      (call : SproutProofAt Concrete.blake chosen.book.current.active a b),
        ReplayScope i.book (Selection.ticket i.book winner) chosen call.edge →
          LocalSproutExtraction (p := Concrete) circuit call)
    (sproutSecurity : ∀ chosen, ∀ route : SproutReplayRoute Concrete i.provider.script native circuit
      Ed25519.concreteSha512 i.book (Selection.ticket i.book winner) chosen,
        ReplaySproutSecurity ctx route base initialSprout cutOpenings) :
    ∃ (chosen : Selection.Result), chosen.book = j.book ∧ chosen.status = .published ∧
      ∃ route : SproutReplayRoute Concrete i.provider.script native circuit
        Ed25519.concreteSha512 i.book (Selection.ticket i.book winner) chosen,
        PublishedOpened (Selection.ticket i.book winner) chosen incumbent sprout route ReplaySelected (family chosen).Chosen := by
  obtain ⟨context,spool,failed,chosen,_,book,published,s,t,replay⟩ := installed.replay.forOpenings
  let checker := chooseRetained i.provider (configured i.provider false false) (persistAttempt context spool failed)
    (i.generation + (Selection.replacement i.book winner).length) i.book (Selection.ticket i.book winner)
  have reached : At (pure ()) t (fun _ _ => True ∧ chosen.status = .published ∧ Returned checker chosen) :=
    At.pure ⟨True.intro,published,s,t,replay⟩
  obtain ⟨_,_,_,_,opening⟩ := LocalHistory.opened_of_publication selected keysSelected reached cut incumbent old
    before contenders withinCut (extract chosen) (family chosen) (security chosen) sprout (sproutExtract chosen)
    (sproutSecurity chosen)
  exact ⟨chosen,book,published,opening⟩

end Openings

/-- `install` consumes the still-live nomination, revalidates the
source-measured suffix and publishes the very book used for continuation.
An explicit allowance may include arbitrary surplus over the measured suffix.
Readiness concerns the reached world and mandatory spool, not a prior success. -/
theorem install_sufficient_allowance {memory sdk root h i s ticket winner} {budget : Option Nat}
    (current : LiveAt memory sdk root h i s)
    (nomination : NominatedAt h i ticket winner)
    (sized : ticket.required ≤ budget.getD ticket.required)
    (host : PublishHost memory s sdk root h i winner current.registry nomination.chosen)
    (finalize : Finalize memory s h i (publicationCommand i winner)) :
    At (install h ticket budget) s (fun out t => ∃ result j,
      out = .ok result ∧ LiveAt memory sdk root h j t ∧ InstalledAt i j winner result ∧
      j.book.tips = i.book.tips ∧ j.book.notices = i.book.notices) := by
  obtain ⟨live,cell,coordinates,session,controller⟩ := current.storage
  obtain ⟨selected⟩ := current.selection
  have provider : i.provider = RawLive.provider live := congrArg Index.provider coordinates
  have invocation : i.invocation = RawLive.invocation live := congrArg Index.invocation coordinates
  have nominationId : i.nomination = RawLive.nomination live := congrArg Index.nomination coordinates
  let key := Selection.ticket i.book winner
  let cmd := SelectionProbe.Command.publish key budget
  let post := fun (out : Except Error Publication) (t : World) => ∃ result j,
    out = .ok result ∧ LiveAt memory sdk root h j t ∧ InstalledAt i j winner result ∧
    j.book.tips = i.book.tips ∧ j.book.notices = i.book.notices
  change At _ s post
  unfold install
  refine (withLive_entry (post := fun out _ t => post out t) cell session ?_).weaken ?_
  · intro u lock ready
    obtain ⟨v,keyAt,transfer⟩ := memory.sameKey (handleKey h) ready
    have ptr : ((handleKey h).ptrEq ((historical% Ticket.key) ticket) : IO Bool) u = .ok true v := by
      rw [nomination.owner]; exact lifted keyAt
    simp only [nomination.saved]
    apply bind_at ptr
    simp only [nomination.invocation,nominationId,nomination.generation,nomination.revision,nomination.rank,
      Selection.ticket,Index.generation,Index.revision,beq_self_eq_true,Bool.and_self,↓reduceIte]
    unfoldHistorical publish
    let meaning := fun (pair : RawLive × Except Error Publication) =>
      ∃ j result, pair.2 = .ok result ∧ SelectedAt j pair.1 ∧
      Nonempty (BranchProbe.LocalSource.StartupSelection sdk j.provider) ∧ Registry sdk root j ∧
      InstalledAt i j winner result ∧ j.book.tips = i.book.tips ∧ j.book.notices = i.book.notices
    have ran := perform_at (m := (handleCell h).mutex) (post := meaning) (memory.available_of transfer ready)
      controller (command := cmd)
      (answer := fun after selected step saved delivery =>
        .ok ((historical% publicationResult) cmd after selected step saved delivery))
      (fun spool failed ctx t started => ?_)
    · refine ran.weaken ?_
      rintro ⟨after,out⟩ _ ⟨held,j,result,ret,selection,certificate,registry,installed,tips,notices⟩
      exact ⟨held,fun _ stored _ => ⟨result,j,ret,(sessionPrivate% LiveAt.mk) ⟨after,stored,selection⟩
        certificate registry,installed,tips,notices⟩⟩
    · have physical : Started v i.provider i.invocation [i.generation,i.revision] cmd spool failed ctx t := by
        simpa only [provider,invocation] using started
      have atLock := lock.compared keyAt transfer
      have standard : Started v i.provider i.invocation [i.generation,i.revision]
          (publicationCommand i winner) spool failed ctx t := ⟨physical.allocated⟩
      let history := retainedSource current.registry
      let picked := nomination.chosen
      let quote := LocalHistory.retainedMeasurement ctx false selected history picked
      obtain ⟨services,job,capacity,refs,initial,issuances,funded,storage,decision⟩ :=
        host v spool failed ctx t atLock standard selected
      obtain ⟨out,z,checked,exactOut,published,retired,matchesTip,greatest,invariant,spine,marked,fresh⟩ :=
        LocalHistory.choose_retained (bytes := 0) (equihash := false) selected refs history picked initial issuances funded storage
      subst out
      obtain ⟨cursor,ops⟩ := decision z marked.1.1.1
      have unique : ∀ a ∈ i.book.tips, a.rank = winner.rank → a = winner :=
        fun a ha rank => current.registry.unique a ha winner greatest.1 rank
      have fits : quote.rows.quota 0 ≤ capacity.spool := funded.split.1.2.2.2.2.2.1
      obtain ⟨w,sealed⟩ := TypedSelection.publish_at (run := i.run) (capacity := capacity.spool)
        (priorBytes := quote.rows.attempts.foldl rowCharge 0) unique picked checked retired ⟨cursor,fits,ops⟩
      let step := publishTransition key quote.result
      let next : SelectionProbe.Session := ⟨quote.result.book,none⟩
      obtain ⟨output,service⟩ := finalize v spool failed ctx t
        (SelectedLock.compared cell ⟨coordinates,session,controller⟩ lock keyAt transfer)
        standard (step,true) w sealed
      let after := finishCommand live cmd ctx step true output
      let j := indexOf after next
      have sameProvider : j.provider = i.provider := provider.symm
      have coords := finishCoordinates (command := cmd) (context := ctx) (output := output)
        (acknowledgedSelection (live := live) (show step.next = some next from rfl))
      have publishedAt : quote.result.status = .published := published
      have committed : step.committed = true := by
        simp only [step,publishTransition,publishedAt]
        rfl
      have rank : j.rank = winner.rank := by
        simp [j,indexOf,after,finishCommand,RawLive.rank,RawLive.mk,selectedInstall,step,publishTransition,key,
          Selection.ticket,publishedAt,show (Selection.Status.published == Selection.Status.published) = true by rfl]
      let result : Publication := ⟨true,none,(Selection.replacement i.book winner).length,
        (historical% observation) after j.book,outputDelivery output⟩
      obtain ⟨_,_,_,_,_,_,contextEq⟩ := physical.allocated
      have reported : ReportedAt i j cmd true result.progress result.delivery := by
        have atReport := finishReported (show SelectedAt i live from ⟨coordinates,session,controller⟩) coords
          (congrArg AttemptContext.operation contextEq) (congrArg AttemptContext.invocation contextEq)
        rw [show (true && step.committed) = true by simp [committed]] at atReport
        exact atReport
      obtain ⟨edges,suffix,originals,observed⟩ := fresh
      have active : CheckedPath sdk j.provider root j.book.current.active := by
        refine ⟨spine,?_⟩
        intro edge mem
        change edge ∈ quote.result.book.current.active.records at mem
        have lists : quote.result.book.current.active.records = edges.reverse ++ quote.base.records :=
          LocalHistory.records_of_suffix suffix
        rw [lists] at mem
        rw [sameProvider]
        rcases List.mem_append.mp mem with new | old
        · exact observed edge (List.mem_reverse.mp new)
        · exact current.registry.active.observed edge (rewind_keeps quote.restored edge old)
      have inventory : Registry sdk root j := by
        refine ⟨current.registry.invariant,current.registry.work,active,?_,current.registry.bounded,
          current.registry.unique,current.registry.noticeRanks⟩
        intro tip mem
        rw [sameProvider]
        exact current.registry.tips tip mem
      refine ⟨(step,true),w,?_,output,service,next,rfl,j,result,?_,coords,
        sameProvider.symm ▸ current.selection,inventory,?_,rfl,rfl⟩
      · have execute : TypedSelection.execute i.provider ctx spool failed i.run cmd =
            TypedSelection.execute i.provider ctx spool failed i.run (publicationCommand i winner) := by
          change TypedSelection.execute i.provider ctx spool failed i.run (.publish key budget) =
            TypedSelection.execute i.provider ctx spool failed i.run (.publish key none)
          rw [TypedSelection.execute_publish, TypedSelection.execute_publish,
            publishAllowance_default (book := i.book) unique picked]
          cases budget with
          | none => rw [publishAllowance_default (book := i.book) unique picked]
          | some budget =>
            rw [SelectionProbe.publishAllowance, chooseRetained_budget_eq picked
              (nomination.suffix ▸ sized)]
        change TypedSelection.runSealed live.provider ctx spool failed i.run cmd t = _
        rw [← provider]
        unfold TypedSelection.runSealed at sealed ⊢
        rw [execute]
        exact sealed
      · unfoldHistorical publicationResult
        simp only [cmd,result,step,publishTransition,Bool.not_true,
          Bool.true_and,quote,LocalHistory.RetainedMeasurement.result]
        rfl
      · refine ⟨rfl,rfl,rfl,rfl,⟨reported.invocation,reported.last,reported.incomplete,reported.sink⟩,
          rfl,rank,rank,rfl,rfl,retired,matchesTip,greatest,invariant,
          ⟨quote.base,edges,quote.restored,suffix,originals,?_⟩,?_,rfl⟩
        · intro e mem
          rw [sameProvider]
          exact observed e mem
        · exact ⟨ctx,spool,failed,quote.result,t,z,w,congrArg AttemptContext.invocation contextEq,
            published,rfl,rfl,checked,sealed⟩
  · rintro _ _ ⟨_,_,cert⟩
    exact cert

/-- Default or explicitly measured allowance. -/
theorem install_with_allowance {memory sdk root h i s ticket winner} {budget : Option Nat}
    (current : LiveAt memory sdk root h i s)
    (nomination : NominatedAt h i ticket winner)
    (sized : budget = none ∨ budget = some ticket.required)
    (host : PublishHost memory s sdk root h i winner current.registry nomination.chosen)
    (finalize : Finalize memory s h i (publicationCommand i winner)) :
    At (install h ticket budget) s (fun out t => ∃ result j,
      out = .ok result ∧ LiveAt memory sdk root h j t ∧ InstalledAt i j winner result ∧
      j.book.tips = i.book.tips ∧ j.book.notices = i.book.notices) := by
  apply install_sufficient_allowance current nomination _ host finalize
  rcases sized with rfl | rfl <;> exact Nat.le_refl _

/-- Default allowance derives the measured suffix length from the retained winner. -/
theorem install_complete {memory sdk root h i s ticket winner}
    (current : LiveAt memory sdk root h i s)
    (nomination : NominatedAt h i ticket winner)
    (host : PublishHost memory s sdk root h i winner current.registry nomination.chosen)
    (finalize : Finalize memory s h i (publicationCommand i winner)) :
    At (install h ticket) s (fun out t => ∃ result j,
      out = .ok result ∧ LiveAt memory sdk root h j t ∧ InstalledAt i j winner result ∧
      j.book.tips = i.book.tips ∧ j.book.notices = i.book.notices) :=
  install_sufficient_allowance current nomination (Nat.le_refl _) host finalize

open Zcash.Primitives JoinSplitPlan

/-- At least one exact PHGR row for an original transaction in the received
block. The property says nothing about a proof-verifier return. -/
def HasOriginalPhgr (parent : State) (input : Input) : Prop :=
  ∀ scope, BranchProbe.LocalSource.Preparation parent input scope →
    ∃ target : Target, target.At scope.commitments.projection.view.transactions 0 ∧
      ∃ row ∈ exactProofs Blake2b256.hash scope.prepared target, row.input.revision = .phgr

def CheckedOriginalPhgr (i : Index) (parent : State) (input : Input) : Prop :=
  ∃ key groth scope, i.provider.proofRoute = ⟨.standalone groth,.standalone key⟩ ∧
    BranchProbe.LocalSource.Preparation parent input scope ∧
    ∃ target : Target, target.At scope.commitments.projection.view.transactions 0 ∧
      ∃ row ∈ exactProofs Blake2b256.hash scope.prepared target, row.input.revision = .phgr ∧
        PHGR.checkProof key row.input.packed row.input.proof = .ok () ∧
        PHGR.HistoricalVerification key row.input.packed row.input.proof

/-- The nonempty Sprout proof observation uses the selected PHGR key of
the same API handle that returned the validated original contender. -/
theorem validate_phgr {memory sdk root h i s x path child}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (source : Valid sdk path.state x.source child)
    (occurrence : HasOriginalPhgr path.state x.source)
    (host : CheckHost memory s sdk h i x path child source)
    (finalize : Finalize memory s h i (checkCommand x)) :
    At (validate h x) s (fun out t => ∃ retained j,
      out = .ok retained ∧ ValidatedAt memory sdk root h i j x path child retained t ∧
        CheckedOriginalPhgr j path.state x.source) := by
  refine (validate_complete current received source host finalize).weaken ?_
  rintro out t ⟨retained,j,returned,checked⟩
  refine ⟨retained,j,returned,checked,?_⟩
  obtain ⟨_,_,_,_,_,_,_,live,_⟩ := checked
  obtain ⟨selected⟩ := live.selection
  obtain ⟨scope,_,_,edge⟩ := source
  obtain ⟨target,original,row,member,revision⟩ := occurrence scope edge.preparation
  have proof := (edge.originalRows selected.phgr selected.groth16).joinSplit.proofs target original row member
  simp only [LocalOriginalRows.ProofEquation, revision] at proof
  exact ⟨selected.phgr,selected.groth16,scope,selected.proofRoute,edge.preparation,target,original,row,member,revision,
    PHGR.checkProof_iff_historical.mpr proof.2.historical,proof.2.historical⟩

export RedJubjub (historicalCoveredLocal_complete historicalCoveredLocalPrefix_complete
  historicalCoveredLocal_from_genesis)
export LocalHistory (from_genesis checked_prefix choose_retained seal_retained opened_of_publication)

end Zcash.Validator.Historical.Proofs
