import Zcash.Validator.Historical.Proofs
import Zcash.Runtime.Historical.WorkerActor

namespace Zcash.Validator.Historical.Proofs

open Zcash.Chain.Historical Zcash.Chain.Historical.Branch
open Zcash.Runtime Zcash.Runtime.Historical Zcash.Runtime.Historical.BranchProbe
open WorkerReplay WorkerPublication
open Zcash.Runtime.Report

local macro "historical%" n:ident : term =>
  return Lean.mkIdent ((Lean.Name.num `_private.Zcash.Validator.Historical 0) ++
    `Zcash.Validator.Historical ++ n.getId.eraseMacroScopes)
local macro "unfoldHistorical " n:ident : tactic => do
  let id := Lean.mkIdent ((Lean.Name.num `_private.Zcash.Validator.Historical 0) ++
    `Zcash.Validator.Historical ++ n.getId.eraseMacroScopes)
  `(tactic| unfold $id:ident)
local macro "sessionPrivate%" n:ident : term =>
  return Lean.mkIdent ((Lean.Name.num `_private.Zcash.Validator.Historical.FacadeSession 0) ++
    `Zcash.Validator.Historical.Proofs ++ n.getId)
local notation "handleCell" => (historical% Handle.cell)
local notation "handleKey" => (historical% Handle.key)

/-- First failed check for a same-handle retained rewind target. The target
is not declared invalid when selection or ancestor policy denies the undo. -/
inductive RewindDenial (book : Selection.Book) (rank : Nat) (path : Path) : Selection.Status → Prop
  | incumbent : Selection.assess book.limits book.current.active book.current.active ≠ .checked →
      RewindDenial book rank path .activeExcluded
  | target {reason} : Selection.assess book.limits book.current.active book.current.active = .checked →
      Selection.assess book.limits book.current.active path = reason → reason ≠ .checked →
      RewindDenial book rank path reason
  | nonAncestor : Selection.assess book.limits book.current.active book.current.active = .checked →
      Selection.assess book.limits book.current.active path = .checked →
      Selection.cut book.current.active path ≠ path.records.length →
      RewindDenial book rank path .wrongContext
  | unavailable {reason} :
      Selection.assess book.limits book.current.active book.current.active = .checked →
      Selection.assess book.limits book.current.active path = .checked →
      Selection.cut book.current.active path = path.records.length →
      Branch.rewind book.current.generation book.current.active
        (Selection.handles book ⟨rank,path⟩) = .error reason → RewindDenial book rank path .pruned
  | mismatch {base} :
      Selection.assess book.limits book.current.active book.current.active = .checked →
      Selection.assess book.limits book.current.active path = .checked →
      Selection.cut book.current.active path = path.records.length →
      Branch.rewind book.current.generation book.current.active
        (Selection.handles book ⟨rank,path⟩) = .ok base →
      ¬ Selection.Matches base path → RewindDenial book rank path .mismatch

private theorem RewindDenial.reached {book path status rank}
    (known : Selection.findTip book rank = some ⟨rank,path⟩) (denial : RewindDenial book rank path status) :
    Selection.rewindKnown book rank = .error status := by
  cases denial with
  | incumbent failed => simp [Selection.rewindKnown,known,failed]; rfl
  | target incumbent target failed =>
    simp [Selection.rewindKnown,known,incumbent,target,failed]; rfl
  | nonAncestor incumbent target failed =>
    simp [Selection.rewindKnown,known,incumbent,target,failed]; rfl
  | unavailable incumbent target ancestor failed =>
    simp [Selection.rewindKnown,known,incumbent,target,ancestor,failed]; rfl
  | mismatch incumbent target ancestor reached failed =>
    simp [Selection.rewindKnown,known,incumbent,target,ancestor,reached,failed]; rfl

/-- A reported refusal advances the command invocation without issuing a
new nomination. Both the saved selection and the issue counter are needed
for the same opaque ticket to authorize the next install. -/
theorem NominatedAt.ofUnchangedSelection {h i ticket winner} {j : Index}
    (nomination : NominatedAt h i ticket winner) (run : j.run = i.run)
    (issued : j.nomination = i.nomination) : NominatedAt h j ticket winner := by
  have book : j.book = i.book := congrArg SelectionProbe.Session.book run
  refine (sessionPrivate% NominatedAt.mk) (by rw [book]; exact nomination.chosen) ?_
    nomination.owner (nomination.invocation.trans issued.symm) ?_ ?_ nomination.rank ?_ ?_
  · simp only [Index.book, run]; exact nomination.saved
  · simp only [Index.generation, book]; exact nomination.generation
  · simp only [Index.revision, book]; exact nomination.revision
  · rw [book]; exact nomination.cut
  · rw [book]; exact nomination.suffix

private theorem rewind_refused_output {memory sdk root h i s target path status}
    {delivery : Delivery → Prop}
    (current : LiveAt memory sdk root h i s) (targetAt : RetainedAt h i target path)
    (denial : RewindDenial i.book target.rank path status)
    (flag : FlagRead memory s h i (.rewind target.rank))
    (finalize : ∀ {live} start spool failed ctx prep, SelectedLock memory s h i (.rewind target.rank) live start →
      Started start i.provider i.invocation [i.generation,i.revision] (.rewind target.rank) spool failed ctx prep →
      ∀ result u, TypedSelection.runSealed i.provider ctx spool failed i.run (.rewind target.rank) prep = .ok result u →
        ∃ output, FinishHost memory (handleCell h).mutex live ctx spool result.1 result.2 u output ∧
          delivery (outputDelivery output)) :
    At (rewind h target) s (fun out t => ∃ result j,
      out = .ok result ∧ LiveAt memory sdk root h j t ∧ j.run = i.run ∧ j.rank = i.rank ∧
      j.nomination = i.nomination ∧ result.committed = false ∧
      result.refusal = some (refusal status) ∧ result.progress = 0 ∧
      result.installed = j.observation ∧ ReportedAt i j (.rewind target.rank) false 0 result.delivery ∧
      delivery result.delivery) := by
  obtain ⟨live,cell,coordinates,session,controller⟩ := current.storage
  have old : SelectedAt i live := ⟨coordinates,session,controller⟩
  let cmd : SelectionProbe.Command := .rewind target.rank
  let step : SelectionProbe.Transition := ⟨some i.run,status,none,0,false,none⟩
  let facts := fun (result : Publication) (j : Index) =>
    j.run = i.run ∧ j.rank = i.rank ∧ j.nomination = i.nomination ∧
      result.committed = false ∧ result.refusal = some (refusal status) ∧ result.progress = 0 ∧
      result.installed = j.observation ∧ ReportedAt i j cmd false 0 result.delivery ∧ delivery result.delivery
  let post := fun (out : Except Error Publication) (t : World) => ∃ result j,
    out = .ok result ∧ LiveAt memory sdk root h j t ∧ facts result j
  change At _ s post
  unfold rewind
  refine (withLive_entry (post := fun out _ t => post out t) cell session ?_).weaken
    (by rintro _ _ ⟨_,_,cert⟩; exact cert)
  intro u lock ready
  obtain ⟨v,key,transfer⟩ := memory.sameKey (handleKey h) ready
  have same : ((handleKey h).ptrEq ((historical% Retained.key) target) : IO Bool) u = .ok true v := by
    rw [targetAt.key]; exact lifted key
  apply bind_at same
  simp only [↓reduceIte]
  unfoldHistorical publish
  let meaning := fun (pair : RawLive × Except Error Publication) => ∃ result j,
    pair.2 = .ok result ∧ SelectedAt j pair.1 ∧ Retains i j ∧ facts result j
  have ran := perform_at (m := (handleCell h).mutex) (post := meaning) (memory.available_of transfer ready)
    session controller (command := cmd)
    (answer := fun after next step saved delivery =>
      .ok ((historical% publicationResult) cmd after next step saved delivery))
    (fun spool failed ctx t started => ?_)
  · refine ran.weaken ?_
    rintro ⟨after,out⟩ _ ⟨held,result,j,ret,index,kept,info⟩
    exact ⟨held,fun _ stored _ => ⟨result,j,ret,(sessionPrivate% LiveAt.mk) ⟨after,stored,index⟩
      (kept.provider.symm ▸ current.selection) (current.registry.ofRetains kept),info⟩⟩
  · have provider : i.provider = RawLive.provider live := congrArg Index.provider coordinates
    have invocation : i.invocation = RawLive.invocation live := congrArg Index.invocation coordinates
    have physical : Started v i.provider i.invocation [i.generation,i.revision] cmd spool failed ctx t := by
      simpa only [provider,invocation] using started
    have atLock := lock.compared key transfer
    have refused := denial.reached targetAt.hit
    have executed : TypedSelection.execute i.provider ctx spool failed i.run cmd t = .ok step t := by
      simp [cmd,step,TypedSelection.execute,SelectionProbe.perform,refused,pureIO]
    obtain ⟨_,_,_,_,_,_,contextEq⟩ := physical.allocated
    have op : ctx.operation = some cmd.name := congrArg AttemptContext.operation contextEq
    have noRow : selectionEvidence i.book.current (some i.run) ctx.operation
        (historicalOutcome ctx.invocation ctx.owner ctx.operation) step = none := by
      have rewindOp : ctx.operation = some "workRewind" := op
      simp [selectionEvidence,rewindOp,step]
    obtain ⟨w,clear⟩ := flag v spool failed ctx t atLock physical
    have sealed := seal_unchanged executed noRow clear
    obtain ⟨output,service,delivered⟩ := finalize v spool failed ctx t
      (SelectedLock.compared cell old lock key transfer) physical (step,true) w sealed
    let j := indexOf (finishCommand live cmd ctx step true output) i.run
    have coords := finishCoordinates (command := cmd) (context := ctx) (output := output)
      (acknowledgedSelection (live := live) (show step.next = some i.run from rfl))
    have kept : Retains i j := ⟨provider.symm,rfl,rfl,rfl,rfl,(congrArg Index.rank coordinates).symm⟩
    let result : Publication := ⟨false,some (refusal status),0,j.observation,outputDelivery output⟩
    have report := finishReported old coords op (congrArg AttemptContext.invocation contextEq)
    refine ⟨(step,true),w,?_,output,service,i.run,rfl,result,j,?_,coords,kept,
      rfl,kept.rank,(congrArg Index.nomination coordinates).symm,rfl,rfl,rfl,rfl,report,delivered⟩
    · simpa only [provider] using sealed
    · have notChecked : status ≠ .checked := by
        cases denial with
        | target _ _ failed => exact failed
        | _ => decide
      unfoldHistorical publicationResult
      cases status <;> first | contradiction | rfl

/-- A rejected same-owner rewind is a normal returned publication value,
with no commit and no generation or revision retirement. It still reports
this invocation, and a returning sink can mark the report incomplete. -/
theorem rewind_refused {memory sdk root h i s target path status}
    (current : LiveAt memory sdk root h i s) (targetAt : RetainedAt h i target path)
    (denial : RewindDenial i.book target.rank path status)
    (flag : FlagRead memory s h i (.rewind target.rank))
    (finalize : Finalize memory s h i (.rewind target.rank)) :
    At (rewind h target) s (fun out t => ∃ result j,
      out = .ok result ∧ LiveAt memory sdk root h j t ∧ j.run = i.run ∧ j.rank = i.rank ∧
      j.nomination = i.nomination ∧ result.committed = false ∧
      result.refusal = some (refusal status) ∧ result.progress = 0 ∧
      result.installed = j.observation ∧ ReportedAt i j (.rewind target.rank) false 0 result.delivery) := by
  refine (rewind_refused_output (delivery := fun _ => True) current targetAt denial flag ?_).weaken ?_
  · intro live start spool failed ctx prep lock started result u ran
    obtain ⟨output,service⟩ := finalize start spool failed ctx prep lock started result u ran
    exact ⟨output,service,trivial⟩
  · rintro _ _ ⟨result,j,ret,live,run,rank,nomination,commit,refused,progress,installed,report,_⟩
    exact ⟨result,j,ret,live,run,rank,nomination,commit,refused,progress,installed,report⟩

/-- A configured callback can finish or tear the report of a noncommitting
rewind. Neither outcome changes its selection or spends the nomination. -/
theorem rewind_refused_withSink {memory sdk root h i s target path status sink complete}
    (current : LiveAt memory sdk root h i s) (targetAt : RetainedAt h i target path)
    (denial : RewindDenial i.book target.rank path status)
    (flag : FlagRead memory s h i (.rewind target.rank))
    (configured : i.sink = some sink)
    (output : SinkOutputHost memory s h i (.rewind target.rank) sink complete) :
    At (rewind h target) s (fun out t => ∃ result j,
      out = .ok result ∧ LiveAt memory sdk root h j t ∧ j.run = i.run ∧ j.rank = i.rank ∧
      j.nomination = i.nomination ∧ result.committed = false ∧
      result.refusal = some (refusal status) ∧ result.progress = 0 ∧
      result.installed = j.observation ∧ ReportedAt i j (.rewind target.rank) false 0 result.delivery ∧
      result.delivery = outputDelivery (some complete)) := by
  refine rewind_refused_output (delivery := (· = outputDelivery (some complete))) current targetAt denial flag ?_
  intro live start spool failed ctx prep lock started result u ran
  have sinkEq : live.sink = some sink := (congrArg Index.sink lock.selected.1).symm.trans configured
  exact ⟨some complete,(output start spool failed ctx prep lock started result u ran).finish sinkEq,rfl⟩

/-- The spool was healthy up to the reached decision. Its mandatory storage
operation reports a failed append or flush and the failure bit is written.
This service says nothing about the selected result or public installation. -/
def DecisionDenied (spool : Attempts) (failed : IO.Ref Bool) (row : Document) (s : World) : Prop :=
  ∃ read attempted stop,
    (failed.get : IO Bool) s = .ok false read ∧
    spool.recordMandatory row read = .ok false attempted ∧
    (failed.set true : IO Unit) attempted = .ok () stop

theorem DecisionDenied.returned {spool failed row s} (physical : DecisionDenied spool failed row s) :
    ∃ t, persistPublication spool failed row s = .ok false t := by
  obtain ⟨_,_,stop,read,saved,marked⟩ := physical
  exact ⟨stop,by simp [persistPublication,bindIO,EST.bind,read,saved,marked,pureIO]⟩

abbrev PublishDeniedHost (memory : Memory) (entry : World) (sdk : Deployment) (root : Zcash.Validation.Historical.State)
    (h : Handle) (i : Index) (winner : Selection.Tip) (history : Registry sdk root i)
    (chosen : Selection.nominate i.book = .ok winner) : Prop :=
  PublishReplayHost memory entry sdk root h i winner history chosen fun context spool failed s step _ _ =>
    ∀ row, selectionEvidence i.book.current (some i.run) context.operation
      (historicalOutcome context.invocation context.owner context.operation) step = some row →
      DecisionDenied spool failed row s

/-- Failed mandatory storage is not a consensus rejection. Having completed
private replay neither admits a new contender nor installs its replacement.
Both complete and incomplete report delivery preserve the same rollback. -/
structure WithheldAt (i j : Index) (winner : Selection.Tip) (result : Publication) : Prop where
  retained : Retains i j
  committed : result.committed = false
  refusal : result.refusal = some (.operational .spool "mandatory spool")
  reached : result.progress = (Selection.replacement i.book winner).length
  observation : result.installed = j.observation
  report : ReportedAt i j (publicationCommand i winner) false result.progress result.delivery
  retired : i.generation < j.generation
  retiredPrivate : i.generation + result.progress ≤ j.generation
  revision : j.revision = i.revision
  refusals : j.book.refusals = i.book.refusals
  noTicket : j.run.saved = none

theorem install_spool_denied {memory sdk root h i s ticket winner}
    (current : LiveAt memory sdk root h i s) (nomination : NominatedAt h i ticket winner)
    (host : PublishDeniedHost memory s sdk root h i winner current.registry nomination.chosen)
    (finalize : Finalize memory s h i (publicationCommand i winner)) :
    At (install h ticket) s (fun out t => ∃ result j,
      out = .ok result ∧ LiveAt memory sdk root h j t ∧ WithheldAt i j winner result) := by
  obtain ⟨live,cell,coordinates,session,controller⟩ := current.storage
  obtain ⟨selected⟩ := current.selection
  have old : SelectedAt i live := ⟨coordinates,session,controller⟩
  have provider : i.provider = RawLive.provider live := congrArg Index.provider coordinates
  have invocation : i.invocation = RawLive.invocation live := congrArg Index.invocation coordinates
  have nominationId : i.nomination = RawLive.nomination live := congrArg Index.nomination coordinates
  let key := Selection.ticket i.book winner
  let cmd := publicationCommand i winner
  let post := fun (out : Except Error Publication) (t : World) => ∃ result j,
    out = .ok result ∧ LiveAt memory sdk root h j t ∧ WithheldAt i j winner result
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
      ∃ j result, pair.2 = .ok result ∧ SelectedAt j pair.1 ∧ WithheldAt i j winner result
    have ran := perform_at (m := (handleCell h).mutex) (post := meaning) (memory.available_of transfer ready)
      session controller (command := cmd)
      (answer := fun after next step saved delivery =>
        .ok ((historical% publicationResult) cmd after next step saved delivery))
      (fun spool failed ctx t started => ?_)
    · refine ran.weaken ?_
      rintro ⟨after,out⟩ _ ⟨held,j,result,ret,index,withheld⟩
      have kept := withheld.retained
      exact ⟨held,fun _ stored _ => ⟨result,j,ret,(sessionPrivate% LiveAt.mk) ⟨after,stored,index⟩
        (kept.provider.symm ▸ current.selection) (current.registry.ofRetains kept),withheld⟩⟩
    · have physical : Started v i.provider i.invocation [i.generation,i.revision] cmd spool failed ctx t := by
        simpa only [provider,invocation] using started
      have atLock := lock.compared keyAt transfer
      let history := retainedSource current.registry
      let picked := nomination.chosen
      let quote := LocalHistory.retainedMeasurement ctx false selected history picked
      obtain ⟨services,job,capacity,refs,initial,issuances,funded,storage,decision⟩ :=
        host v spool failed ctx t atLock physical selected
      obtain ⟨out,z,checked,exactOut,_,retired,_,greatest,_,_,marked,_⟩ :=
        LocalHistory.choose_retained (bytes := 0) (equihash := false) selected refs history picked initial issuances funded storage
      subst out
      have unique : ∀ a ∈ i.book.tips, a.rank = winner.rank → a = winner :=
        fun a ha rank => current.registry.unique a ha winner greatest.1 rank
      let step := publishTransition key quote.result
      have executed : TypedSelection.execute i.provider ctx spool failed i.run cmd t = .ok step z := by
        change TypedSelection.execute i.provider ctx spool failed i.run (.publish key none) t = _
        rw [TypedSelection.execute_publish, publishAllowance_default unique picked]
        have actual : chooseRetained i.provider (WorkerAuthorization.configured i.provider false false)
            (persistAttempt ctx spool failed) (i.run.book.current.generation + (Selection.replacement i.book winner).length)
            i.run.book key t = .ok quote.result z := checked
        simp only [bindIO,EST.bind,actual,pureIO,step]
      obtain ⟨row,required⟩ := WorkerSelected.selectedEvidence_some (run := i.run) (key := key)
        (op := ctx.operation) (outcome := historicalOutcome ctx.invocation ctx.owner ctx.operation) retired
      obtain ⟨w,denied⟩ := (decision z marked.1.1.1 row required).returned
      have stepAt : TypedSelection.runSealed i.provider ctx spool failed i.run cmd t = .ok (step,false) w := by
        have deniedStep := (WorkerActor.late_refusal (actor := RawLive.actor live) (context := ctx) session executed
          (by simpa only [session,controller] using required) denied).1
        simpa only [TypedSelection.runSealed,session,controller] using deniedStep
      obtain ⟨output,service⟩ := finalize v spool failed ctx t
        (SelectedLock.compared cell old lock keyAt transfer) physical (step,false) w stepAt
      let next : SelectionProbe.Session := ⟨{i.book with
        current := rollback i.book.current quote.result.book.current},none⟩
      let after := finishCommand live cmd ctx step false output
      let j := indexOf after next
      have side : (selectedInstall (RawLive.actor live).controller (RawLive.actor live).selection step false).selection =
          some next := by
        simp only [selectedInstall,session,controller,step,publishTransition,Bool.false_eq_true,↓reduceIte,
          Option.map,Option.getD,next]
      have coords := finishCoordinates (command := cmd) (context := ctx) (output := output) side
      have kept : Retains i j :=
        ⟨provider.symm,rfl,rfl,rfl,rfl,(congrArg Index.rank coordinates).symm⟩
      let result : Publication := ⟨false,some (.operational .spool "mandatory spool"),step.progress,
        j.observation,outputDelivery output⟩
      obtain ⟨_,_,_,_,_,_,contextEq⟩ := physical.allocated
      have report := finishReported old coords (congrArg AttemptContext.operation contextEq)
        (congrArg AttemptContext.invocation contextEq)
      have generation : quote.result.book.current.generation =
          i.generation + max (Selection.replacement i.book winner).length 1 := rfl
      have through : i.generation + result.progress ≤ j.generation := by
        change i.generation + (Selection.replacement i.book winner).length ≤
          (rollback i.book.current quote.result.book.current).generation
        have leMax := (rollback_keeps i.book.current quote.result.book.current).2.2
        exact (Nat.add_le_add_left (Nat.le_max_left _ _) i.generation).trans (generation ▸ leMax)
      refine ⟨(step,false),w,?_,output,service,next,side,j,result,?_,coords,kept,rfl,rfl,rfl,rfl,report,
        (rollback_keeps i.book.current quote.result.book.current).2.1,through,rfl,rfl,rfl⟩
      · simpa only [provider] using stepAt
      · rfl
  · rintro _ _ ⟨_,_,cert⟩
    exact cert

/-- Retry only after mandatory storage withheld publication. A committed
publication with incomplete delivery returns without a second selection. -/
def retryAfterStorage (h : Handle) (ticket : Ticket) : IO (Except Error (Publication × Option Publication)) := do
  match ← install h ticket with
  | .error e => return .error e
  | .ok first =>
    match first.committed, first.refusal with
    | false, some (.operational .spool _) =>
      match ← nominate h with
      | .error e => return .error e
      | .ok fresh => return (← install h fresh).map (fun final => (first,some final))
    | _, _ => return .ok (first,none)

/-- The fresh comparison and revalidation occur on the actual rolled-back
book, not on the private replay or the pre-invocation generation. -/
theorem retryAfterStorage_complete {memory sdk root h i s ticket winner}
    (current : LiveAt memory sdk root h i s) (nomination : NominatedAt h i ticket winner)
    (host : PublishDeniedHost memory s sdk root h i winner current.registry nomination.chosen)
    (finalize : Finalize memory s h i (publicationCommand i winner))
    (nominationSupply : ∀ j t first, LiveAt memory sdk root h j t → WithheldAt i j winner first →
      SelectionReady j ∧ DecisionStorage memory t h j .plan (nominationDecision j) ∧ Finalize memory t h j .plan)
    (retrySupply : ∀ j t newTicket tip (live : LiveAt memory sdk root h j t)
        (election : NominatedAt h j newTicket tip),
      PublishHost memory t sdk root h j tip live.registry election.chosen ∧
        Finalize memory t h j (publicationCommand j tip)) :
    At (retryAfterStorage h ticket) s (fun out t => ∃ first final j nominated k tip,
      out = .ok (first,some final) ∧ WithheldAt i j winner first ∧
        nominated.book = j.book ∧ InstalledAt nominated k tip final ∧ LiveAt memory sdk root h k t) := by
  unfold retryAfterStorage
  apply (install_spool_denied current nomination host finalize).bind
  rintro _ u ⟨first,j,rfl,live,withheld⟩
  simp only [withheld.committed,withheld.refusal]
  obtain ⟨policy,storage,cleanup⟩ := nominationSupply j u first live withheld
  apply (nominate_complete live policy storage cleanup).bind
  rintro _ v ⟨fresh,nominated,tip,rfl,same,ready,election,_⟩
  obtain ⟨supply,finish⟩ := retrySupply nominated v fresh tip ready election
  apply (install_complete ready election supply finish).bind
  rintro _ _ ⟨final,k,rfl,after,installed,_,_⟩
  exact At.pure ⟨first,final,j,nominated,k,tip,rfl,withheld,same,installed,after⟩

theorem retryAfterStorage_committed {memory sdk root h i s ticket winner}
    (current : LiveAt memory sdk root h i s) (nomination : NominatedAt h i ticket winner)
    (host : PublishHost memory s sdk root h i winner current.registry nomination.chosen)
    (finalize : Finalize memory s h i (publicationCommand i winner)) :
    At (retryAfterStorage h ticket) s (fun out t => ∃ first j,
      out = .ok (first,none) ∧ InstalledAt i j winner first ∧ LiveAt memory sdk root h j t) := by
  unfold retryAfterStorage
  apply (install_complete current nomination host finalize).bind
  rintro _ _ ⟨first,j,rfl,live,installed,_,_⟩
  simp only [installed.committed]
  exact At.pure ⟨first,j,rfl,installed,live⟩

theorem InstalledAt.tornObservation {i j winner result} (installed : InstalledAt i j winner result)
    (torn : result.delivery = .incomplete) :
    result.installed.incomplete = some
      ⟨i.invocation,some (publicationCommand i winner).name,j.generation,true,result.progress,.incomplete⟩ := by
  rw [installed.observation]
  change j.incomplete = _
  simp only [installed.report.incomplete,torn,↓reduceIte,installed.report.last]

theorem InstalledAt.keptIncomplete {i j winner result} (installed : InstalledAt i j winner result)
    (delivered : result.delivery ≠ .incomplete) :
    result.installed.incomplete = i.incomplete := by
  rw [installed.observation]
  change j.incomplete = _
  simp only [installed.report.incomplete,delivered,↓reduceIte]

/-- The first observation after either successful sink delivery or a torn
one reads the same installed book. No validation is replayed to recover it. -/
theorem observe_installed {memory sdk root h i j s winner result}
    (after : LiveAt memory sdk root h j s) (installed : InstalledAt i j winner result) :
    At (observe h) s (fun out t => out = .ok result.installed ∧ LiveAt memory sdk root h j t) := by
  simpa only [installed.observation] using observe_complete after

end Zcash.Validator.Historical.Proofs
