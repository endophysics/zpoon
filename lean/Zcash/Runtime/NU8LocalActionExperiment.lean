module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Experimental.NU8.Selection.LiveBook
import all Zcash.Experimental.NU8.Selection.Atomic
import all Zcash.Experimental.NU8.Selection.Exec
import all Zcash.Experimental.NU8.Parallel.SpendBatch.PublicationProbability
import all Zcash.Runtime.NU8LocalActionSelected
public import Zcash.Runtime.NU8PublicationExperiment
public import Zcash.Runtime.NU8LocalActionSelected

public section
namespace Zcash.Runtime.NU8LocalAction

open Lean Zcash.Experimental.NU8 Acceptance Parallel.SpendBatch
open Zcash.Chain.Historical.Branch (Path)
open Zcash.Runtime.Historical
open NU8BatchPublication
open Selection.LiveBook (Call CheckCall CompleteCall PublishCall ReplayCalls)

abbrev actionCheck (d : Deployment) (check : NU8Acceptance.ActionCheck) (log : IO.Ref (Array Json)) :=
  selectedActionAttempt d.providers check d.handle.session log

/-- The selected validation has actually returned. The frame supplies only the
owner's interleaving, and is needed only for a reached modern worker. -/
@[expose] def CallFrame (d : Deployment) (check : NU8Acceptance.ActionCheck) (i : Invocation)
    (b : Selection.Book) (call : Call) (s t : World) (ran : call.Returns (i.actionValidators d check b) s t) : Prop :=
  match call, ran with
  | .historical .., _ => True
  | .modern _ _ _, ran =>
    ActionInterpreted (d := d) (i.action_modern_returned (d := d) (check := check) (b := b) ran).choose_spec

theorem CallFrame.modern {d check i b session q out s t u}
    (ran : (Call.modern session q out).Returns (i.actionValidators d check b) s t)
    (worker : selectedActionAttempt d.providers check session i.log q s = .ok (.ok out) u)
    (frame : ActionInterpreted (d := d) worker) : CallFrame d check i b (.modern session q out) s t ran := by
  have reached := i.action_modern_returned (d := d) (check := check) (b := b) ran
  have same := (EST.Out.ok.inj (worker.symm.trans reached.choose_spec)).2
  subst u
  exact frame

private def PaidCall (d : Deployment) : Call → Prop
  | .historical .. => True
  | .modern _ _ out => ∀ e ∈ out.assurance.entries, d.Paid e

private theorem CallFrame.paid {d check i b call s t} {ran : call.Returns (i.actionValidators d check b) s t}
    (frame : CallFrame d check i b call s t ran) : PaidCall d call := by
  cases call with
  | historical => exact trivial
  | modern session q out =>
    exact action_interpreted_paid (ran := (i.action_modern_returned (d := d) (check := check) (b := b) ran).choose_spec)
      frame

/-- Interpret the locally selected worker's successful result at its actual
endpoints, with the same retained observations used for charging and for
the conditional authorization consequence. -/
theorem worker_installed {d : Deployment} {check m session log q out s t}
    (ran : selectedActionAttempt d.providers check session log q s = .ok (.ok out) t)
    (frame : ActionInterpreted (d := d) ran) (laws : Exchanges d.providers check m)
    (before : Fidelity (selectedMeaning d.providers check m) q.before) (safe : ¬ TranscriptBad out.batch) :
    (∀ e ∈ out.assurance.entries, d.Paid e) ∧ Installed d.providers check m session out :=
  ⟨action_interpreted_paid frame,selected_installed ⟨s,t,ran⟩ laws before safe⟩

/-- Retention records the actual selected check and the ledger proof for its
image. Rewinding never acquires new evidence or changes a past mode. -/
inductive SelectedPath (d : Deployment) (check : NU8Acceptance.ActionCheck) (old : BranchProbe.Providers)
    (memo : Option (IO.Ref ProtocolSinsemilla.Memo)) (root : Path) (session : Nat) : Selection.Path → Prop
  | start : SelectedPath d check old memo root session ⟨⟨root,[]⟩,[]⟩
  | next {p g x traces limit} (prior : SelectedPath d check old memo root session p)
      (ok : Selection.Checked ⟨p,g,session⟩ x)
      (checked : Selection.ObservedEdge (validators old d.providers check memo traces limit)
        ⟨p,g,session⟩ x ok.image)
      (paid : ∀ e ∈ ok.image.batchEntries, d.Paid e) :
      SelectedPath d check old memo root session (Selection.install ok).active

private theorem SelectedPath.issued {d check old memo root session p}
    (h : SelectedPath d check old memo root session p) : Issued old d.providers check memo root session p := by
  induction h with
  | start => exact .start
  | next _ ok checked _ ih => exact .next ih ok checked

private theorem SelectedPath.paid {d check old memo root session p}
    (h : SelectedPath d check old memo root session p) : ∀ e ∈ p.image.batchEntries, d.Paid e := by
  cases h with
  | start => simp [Selection.Image.batchEntries]
  | next _ _ _ paid => exact paid

private theorem SelectedPath.rewind {d check old memo root session p generation keys base}
    (h : SelectedPath d check old memo root session p)
    (cut : Selection.rewind session generation p keys = .ok base) : SelectedPath d check old memo root session base := by
  induction keys generalizing p with
  | nil =>
    simp only [Selection.rewind,Zcash.Chain.Retained.rewind,Except.ok.injEq] at cut
    exact cut ▸ h
  | cons key rest ih =>
    cases h with
    | start => simp [Selection.rewind,Zcash.Chain.Retained.rewind,Selection.pop] at cut
    | @next p g x _ _ prior ok checked paid =>
      by_cases good : g < generation ∧ x.rank = key
      · exact ih prior (by simpa [Selection.rewind,Zcash.Chain.Retained.rewind,Selection.pop,Selection.install,
          Selection.before,good] using cut)
      · simp [Selection.rewind,Zcash.Chain.Retained.rewind,Selection.pop,Selection.install,Selection.before,good] at cut

private theorem SelectedPath.keep {d check old memo root c x s t call traces limit}
    (h : SelectedPath d check old memo root c.session c.active) (ok : Selection.Checked c x)
    (hit : CheckCall (validators old d.providers check memo traces limit) c x s t ok.image call)
    (paid : PaidCall d call) : SelectedPath d check old memo root c.session (Selection.install ok).active := by
  refine .next (p := c.active) (g := c.generation) (traces := traces) (limit := limit) h ok ?_ ?_
  · generalize ok.image = after at hit ⊢
    cases hit with
    | historical out lane ran => exact .historical out lane ⟨s,t,ran⟩
    | modern out lane empty ran => exact .modern out lane empty ⟨s,t,ran⟩
  · generalize ok.image = after at hit ⊢
    cases hit with
    | historical => simp [Selection.Image.batchEntries]
    | modern out lane empty ran =>
      intro e mem
      rcases List.mem_append.mp mem with fresh | before
      · exact paid e fresh
      · exact h.paid e before

private theorem retainReplay {d check old memo root traces limit c xs next s t calls}
    (run : ReplayCalls (validators old d.providers check memo traces limit) c xs next s t calls)
    (h : SelectedPath d check old memo root c.session c.active)
    (law : ∀ hit ∈ calls, PaidCall d hit.call) : SelectedPath d check old memo root c.session next.active := by
  induction run with
  | nil => exact h
  | cons ok reached _ ih =>
    exact ih (h.keep ok reached (law _ List.mem_cons_self)) (fun v mem => law v (List.mem_cons_of_mem _ mem))

structure SelectedBook (d : Deployment) (check : NU8Acceptance.ActionCheck) (old : BranchProbe.Providers)
    (memo : Option (IO.Ref ProtocolSinsemilla.Memo)) (root : Path) (book : Selection.Book) : Prop where
  current : SelectedPath d check old memo root book.current.session book.current.active
  tips : ∀ tip ∈ book.tips, SelectedPath d check old memo root book.current.session tip.path

private theorem SelectedBook.reframe {d check old memo root b next} (h : SelectedBook d check old memo root b)
    (active : next.current.active = b.current.active) (session : next.current.session = b.current.session)
    (tips : next.tips = b.tips) : SelectedBook d check old memo root next := by
  exact ⟨by simpa only [active,session] using h.current,by simpa only [session,tips] using h.tips⟩

private theorem SelectedBook.receive {d check old memo root b n next rank}
    (h : SelectedBook d check old memo root b) (ran : Selection.receive b n = .ok (next,rank)) :
    SelectedBook d check old memo root next := by
  unfold Selection.receive at ran
  split at ran
  · contradiction
  · split at ran
    · contradiction
    · have eq := congrArg Prod.fst (Except.ok.inj ran)
      cases result : Zcash.Chain.Historical.Selection.register b.journal n with
      | mk journal k =>
        simp only [Selection.register,result] at eq
        subst next
        exact h.reframe rfl rfl rfl

private theorem SelectedBook.detach {d check old memo root b next rank}
    (h : SelectedBook d check old memo root b) (ran : Selection.detach b rank = .ok next) :
    SelectedBook d check old memo root next := by
  cases found : Selection.findTip b rank with
  | none => simp [Selection.detach,found,throw] at ran
  | some tip =>
    by_cases active : Selection.assess b.journal.limits b.current.active b.current.active = .checked
    · by_cases policy : Selection.assess b.journal.limits b.current.active tip.path = .checked
      · by_cases ancestor : Selection.cut b.current.active tip.path = tip.path.frames.length
        · cases cut : Selection.rewind b.current.session b.current.generation b.current.active
              (Selection.handles b.current.active tip.path) with
          | error e => simp [Selection.detach,found,active,policy,ancestor,cut,throw] at ran
          | ok base =>
            by_cases same : Selection.Matches base tip.path
            · simp [Selection.detach,found,active,policy,ancestor,cut,same,pure,Except.pure] at ran
              subst next
              exact ⟨h.current.rewind cut,h.tips⟩
            · simp [Selection.detach,found,active,policy,ancestor,cut,same,bind,Except.bind,throw] at ran
        · simp [Selection.detach,found,active,policy,ancestor,bind,Except.bind,throw] at ran
      · simp [Selection.detach,found,active,policy,bind,Except.bind,throw] at ran
    · simp [Selection.detach,found,active,bind,Except.bind,throw] at ran

private theorem SelectedBook.complete {d check root b key x s t result} {i : Invocation}
    (h : SelectedBook d check i.old i.memo root b)
    (ran : Selection.completeM (i.actionValidators d check b) b key x s = .ok result t)
    (frames : ∀ call u w (hit : CompleteCall (i.actionValidators d check b) b key x s t call u w),
      CallFrame d check i b call u w hit.returns) : SelectedBook d check i.old i.memo root result.1 := by
  unfold Selection.completeM at ran
  cases ready : Selection.checkedAt b key x with
  | error e => simp only [ready] at ran; cases ran; exact h
  | ok parent =>
    simp only [ready] at ran
    obtain ⟨out,u,checked,returned⟩ := returned_bind ran
    cases out with
    | error e => cases returned; exact h.reframe rfl rfl rfl
    | ok ok =>
      cases returned
      obtain ⟨_,_,_,mem,_,_⟩ := Selection.Registry.checkedAt_info ready
      obtain ⟨call,hit⟩ := Selection.LiveBook.checkCall checked
      refine ⟨h.current,fun tip found => ?_⟩
      rcases List.mem_cons.mp found with rfl | earlier
      · exact (h.tips parent mem).keep ok hit (frames call s t ⟨parent,ok,ready,checked,rfl,rfl,hit⟩).paid
      · exact h.tips tip earlier

private theorem SelectedBook.publish {d check root b key s t result} {i : Invocation}
    (h : SelectedBook d check i.old i.memo root b)
    (ran : Selection.publishM (i.actionValidators d check b) b key s = .ok result t)
    (frames : ∀ call u w (hit : PublishCall (i.actionValidators d check b) b key s t call u w),
      CallFrame d check i b call u w hit.returns) : SelectedBook d check i.old i.memo root result.book := by
  unfold Selection.publishM at ran
  cases picked : Selection.nominate b with
  | error e => simp only [picked] at ran; cases ran; exact h
  | ok tip =>
    by_cases own : key = Selection.ticket b tip
    · simp only [picked,own,↓reduceIte] at ran
      obtain ⟨out,u,switched,after⟩ := returned_bind ran
      cases after
      cases failed : out.failure with
      | some e =>
        exact h.reframe (by simp [Selection.finish,failed]) (by simp [Selection.finish,failed])
          (by simp [Selection.finish,failed])
      | none =>
        by_cases same : Selection.Matches out.published.active tip.path
        · obtain ⟨base,next,calls,cut,replayed,installed⟩ := Selection.LiveBook.switchCalls switched failed
          have path := retainReplay replayed (h.current.rewind cut) (fun hit mem =>
            (frames hit.call hit.start hit.finish ⟨tip,base,next,calls,picked,own,cut,replayed,mem⟩).paid)
          obtain ⟨_,_,bookEq⟩ := Selection.Atomic.finish_success
            (show (Selection.finish b tip out).status = .published by simp [Selection.finish,failed,same])
          have current := (congrArg Selection.Book.current bookEq).trans installed
          have active : (Selection.finish b tip out).book.current.active = next.active := by
            rw [current]; split <;> rfl
          have session : (Selection.finish b tip out).book.current.session = b.current.session := by
            rw [current]; split <;> exact replayed.session
          exact ⟨active ▸ (session.symm ▸ path),
            by simpa only [congrArg Selection.Book.tips bookEq,session] using h.tips⟩
        · exact h.reframe (by simp [Selection.finish,failed,same]) (by simp [Selection.finish,failed,same])
            (by simp [Selection.finish,failed,same])
    · simp only [picked,own,↓reduceIte] at ran
      cases ran
      exact h

/-- Both the returned state and every eligible retained competitor carry
actual local Action inventory. The exclusion therefore covers all of them. -/
@[expose] def SelectionValid (d : Deployment) (check : NU8Acceptance.ActionCheck) (m : Meaning)
    (b : Selection.Book) (key : Selection.Ticket) (result : Selection.Result) : Prop :=
  ∃ tip, Selection.Greatest (Selection.roster b) tip ∧ key = Selection.ticket b tip ∧
    Selection.Matches result.book.current.active tip.path ∧
    ImageFacts d.providers check m b.current.session result.book.current.active.image ∧
    ∀ t ∈ Selection.eligible b, ImageFacts d.providers check m b.current.session t.path.image

private theorem SelectedBook.publication {d check m root b key s t result} {i : Invocation}
    (h : SelectedBook d check i.old i.memo root b)
    (laws : PublicationLaws i.old d.providers check m i.memo) (initial : HistoryRoot d.providers check m root)
    (ran : Selection.publishM (i.actionValidators d check b) b key s = .ok result t)
    (frames : ∀ call u w (hit : PublishCall (i.actionValidators d check b) b key s t call u w),
      CallFrame d check i b call u w hit.returns) (success : result.status = .published) :
    (∀ e ∈ Selection.LiveBook.entries b result, d.Paid e) ∧
    (¬ TranscriptBad ((Selection.LiveBook.entries b result).map OwnedEntry.observation) →
      SelectionValid d check m b key result) := by
  have actual := h.publish ran frames
  constructor
  · intro e mem
    rcases List.mem_append.mp mem with current | contenders
    · exact actual.current.paid e current
    · obtain ⟨tip,eligible,used⟩ := List.mem_flatMap.mp contenders
      exact (h.tips tip (Selection.Registry.eligible_iff.mp eligible).1).paid e used
  · exact selected_publication laws initial h.current.issued
      (fun tip mem => (h.tips tip (Selection.Registry.eligible_iff.mp mem).1).issued) ⟨s,t,ran⟩ success

private def ReadyFacts (d : Deployment) (check : NU8Acceptance.ActionCheck) (m : Meaning)
    (session : Nat) {q : Scope} (out : Ready q) :=
  (∀ e ∈ out.assurance.entries, d.Paid e) ∧
  (¬ TranscriptBad out.batch → Fidelity (selectedMeaning d.providers check m) q.before →
    Installed d.providers check m session out)

private inductive AcceptanceHistory (d : Deployment) (check : NU8Acceptance.ActionCheck) (m : Meaning)
    (root : Path) : Retained.Path → Prop
  | start : AcceptanceHistory d check m root ⟨.historical root.state,[]⟩
  | next {prior : Retained.Path} {issued : Nat} {source : Retained.Input}
      (history : AcceptanceHistory d check m root prior) (ok : Ready (scope prior.state.view issued source))
      (fact : ReadyFacts d check m d.handle.session ok) :
      AcceptanceHistory d check m root ⟨.modern ok.after, ⟨issued,source,prior.state,ok⟩ :: prior.records⟩

private theorem AcceptanceHistory.rewind {d check m root path keys cut session generation}
    (h : AcceptanceHistory d check m root path) (ran : RetainedCore.rewind session generation path keys = .ok cut) :
    AcceptanceHistory d check m root cut := by
  induction keys generalizing path with
  | nil =>
    simp [RetainedCore.rewind] at ran
    subst path
    exact h
  | cons key keys ih =>
    cases h with
    | start => simp [RetainedCore.rewind,RetainedCore.undo] at ran
    | @next path issued source prior ok fact =>
      by_cases good : RetainedCore.applicable
          ⟨⟨.modern ok.after, ⟨issued,source,path.state,ok⟩ :: path.records⟩,generation,session⟩
          ⟨issued,source,path.state,ok⟩ key = true
      · exact ih prior (by simpa [RetainedCore.rewind,RetainedCore.undo,good] using ran)
      · simp [RetainedCore.rewind,RetainedCore.undo,good] at ran

private theorem AcceptanceHistory.paid {d check m root path} (h : AcceptanceHistory d check m root path) :
    ∀ e ∈ LivePath.entries path, d.Paid e := by
  induction h with
  | start => simp [LivePath.entries]
  | next _ _ fact ih =>
    intro e mem
    rcases List.mem_append.mp mem with fresh | before
    · exact fact.1 e fresh
    · exact ih e before

/-- Acceptance preserves the ordered original occurrences and the local
inventory of every installed edge, not just the tip. -/
@[expose] def AcceptanceValid (d : Deployment) (check : NU8Acceptance.ActionCheck) (m : Meaning)
    (root : Path) (path : Retained.Path) : Prop :=
  (∃ steps, Chain (selectedMeaning d.providers check m) (embed root.state) steps path.state.view ∧
    steps.map Occurrence.request = path.records.map (fun e => scope e.before.view e.issued e.source)) ∧
  ∀ edge ∈ path.records, Installed d.providers check m d.handle.session edge.checked

private theorem AcceptanceHistory.inventory {d check m root path} (h : AcceptanceHistory d check m root path)
    (start : Fidelity (selectedMeaning d.providers check m) (embed root.state))
    (safe : ¬ TranscriptBad (LivePath.batch path)) : AcceptanceValid d check m root path := by
  have reached : Active (selectedMeaning d.providers check m) root path ∧
      ∀ edge ∈ path.records, Installed d.providers check m d.handle.session edge.checked := by
    induction h with
    | start => exact ⟨.root rfl,by simp⟩
    | @next prior _ _ _ ok fact ih =>
      simp only [LivePath.batch,LivePath.entries,List.flatMap_cons,List.map_append] at safe
      have old := ih (fun ⟨o,seen,bad⟩ => safe ⟨o,List.mem_append_right _ seen,bad⟩)
      have good := fact.2 (fun ⟨o,seen,bad⟩ => safe ⟨o,List.mem_append_left _ seen,bad⟩)
      refine ⟨.next old.1 ok (fun fidelity => ?_),fun edge found => ?_⟩
      · obtain ⟨_,_,_,_,_,_,_,step,_⟩ := good fidelity
        exact ⟨_,_,_,_,_,_,_,step⟩
      · rcases List.mem_cons.mp found with rfl | earlier
        · obtain ⟨_,trace,_⟩ := accept_history_of_fidelity start old.1
          exact good (trace.fidelity start)
        · exact old.2 edge earlier
  exact ⟨accept_history_of_fidelity start reached.1,reached.2⟩

private theorem AcceptanceHistory.replay {d check m root log work inputs next s t seen}
    (h : AcceptanceHistory d check m root work.active)
    (ran : LivePath.Replay (actionCheck d check log) work inputs next s t seen)
    (fresh : ∀ r ∈ seen, ReadyFacts d check m d.handle.session r.ready) :
    AcceptanceHistory d check m root next.active := by
  induction ran with
  | nil => exact h
  | cons ok returned _ ih =>
    exact ih (.next h ok (fresh _ List.mem_cons_self)) (fun r mem => fresh r (List.mem_cons_of_mem _ mem))

private theorem AcceptanceHistory.command {d check m root log c keys inputs s t out seen}
    (h : AcceptanceHistory d check m root c.active)
    (ran : LivePath.Command (actionCheck d check log) c keys inputs s t out seen)
    (laws : Exchanges d.providers check m)
    (frames : ∀ hit ∈ seen, ActionInterpreted (d := d) hit.returned) :
    AcceptanceHistory d check m root out.published.active := by
  cases ran with
  | refused _ same => exact same.symm ▸ h
  | accepted cut replay _ installed _ =>
    rw [installed]
    exact (h.rewind cut).replay replay fun hit mem =>
      ⟨action_interpreted_paid (frames hit mem),fun safe before =>
        selected_installed ⟨hit.before,hit.after,hit.returned⟩ laws before safe⟩

@[expose] def LocalValid (d : Deployment) (check : NU8Acceptance.ActionCheck) (m : Meaning) (root : Path) :
    Publication → Prop
  | .acceptance c => AcceptanceValid d check m root c.active
  | .selection b key result => SelectionValid d check m b key result

abbrev ActionWorker (d : Deployment) (check : NU8Acceptance.ActionCheck) : Worker :=
  selectedActionAttempt d.providers check

/-- One owner, one ordered execution. Selected-worker visits are never
removed by rollback, detachment, losing the work comparison, or a mode
change. Retained authorization continues to refer to the originally used
worker, not to the policy at the final world. -/
inductive LocalExecution (d : Deployment) (check : NU8Acceptance.ActionCheck) (m : Meaning) (root : Path)
    (old : BranchProbe.Providers) (memo : Option (IO.Ref ProtocolSinsemilla.Memo)) :
    Machine → List Publication → World → World → List (ActionVisit d check) → Prop
  | acceptance {u} (initial : Fidelity (selectedMeaning d.providers check m) (embed root.state)) :
      LocalExecution d check m root old memo (.acceptance (.start d.handle.session root.state)) [] u u []
  | selection {u} {past : Zcash.Chain.Historical.Branch.Controller}
      (limits : Zcash.Chain.Historical.Selection.Limits) (same : past.active = root)
      (initial : HistoryRoot d.providers check m root) :
      LocalExecution d check m root old memo (.selection (Selection.start past d.handle.session limits)) [] u u []
  | gap {state xs u s t vs} (prior : LocalExecution d check m root old memo state xs u s vs)
      (later : OwnerContinues d s t) : LocalExecution d check m root old memo state xs u t vs
  | change {c xs keys inputs u s t out vs} (prior : LocalExecution d check m root old memo (.acceptance c) xs u s vs)
      (log : IO.Ref (Array Json))
      (ran : Retained.switchM (actionCheck d check log) c keys inputs s = .ok out t)
      (laws : Exchanges d.providers check m)
      (frames : ∀ hit ∈ (LivePath.switch_trace ran).choose, ActionInterpreted (d := d) hit.returned) :
      LocalExecution d check m root old memo (.acceptance out.published) (issued out xs) u t
        (vs ++ workerSwitchVisits d (ActionWorker d check) log c keys inputs s)
  | resume {c xs pending session generation input u s t out vs}
      (prior : LocalExecution d check m root old memo (.acceptance c) xs u s vs) (log : IO.Ref (Array Json))
      (ran : Retained.resumeM (actionCheck d check log) c pending session generation input s = .ok out t)
      (laws : Exchanges d.providers check m)
      (frames : ∀ hit ∈ (LivePath.resume_trace ran).choose, ActionInterpreted (d := d) hit.returned) :
      LocalExecution d check m root old memo (.acceptance out.published) (issued out xs) u t
        (vs ++ workerResumeVisits d (ActionWorker d check) log c pending session generation input s)
  | acceptanceMode {c xs u s t vs mode} (prior : LocalExecution d check m root old memo (.acceptance c) xs u s vs)
      (ran : NU8BatchOwner.setMode d.handle mode s = .ok () t) :
      LocalExecution d check m root old memo (.acceptance (RetainedCore.retire c)) xs u t vs
  | receive {b xs u s vs n next rank} (prior : LocalExecution d check m root old memo (.selection b) xs u s vs)
      (ran : Selection.receive b n = .ok (next,rank)) : LocalExecution d check m root old memo (.selection next) xs u s vs
  | detach {b xs u s vs next rank} (prior : LocalExecution d check m root old memo (.selection b) xs u s vs)
      (ran : Selection.detach b rank = .ok next) : LocalExecution d check m root old memo (.selection next) xs u s vs
  | configure {b xs u s vs} (prior : LocalExecution d check m root old memo (.selection b) xs u s vs)
      (limits : Zcash.Chain.Historical.Selection.Limits) :
      LocalExecution d check m root old memo (.selection (Selection.configure b limits)) xs u s vs
  | selectionMode {b xs u s t vs mode} (prior : LocalExecution d check m root old memo (.selection b) xs u s vs)
      (ran : NU8BatchOwner.setMode d.handle mode s = .ok () t) :
      LocalExecution d check m root old memo (.selection (Selection.attempted b)) xs u t vs
  | complete {b xs key request u s t result vs} (prior : LocalExecution d check m root old memo (.selection b) xs u s vs)
      (log : IO.Ref (Array Json)) (budget : Nat)
      (frame : Invocation.ActionTraceFrame d ⟨old,log,memo,budget⟩ check b)
      (ran : Selection.completeM (Invocation.actionValidators ⟨old,log,memo,budget⟩ d check b) b key request s = .ok result t)
      (frames : ∀ call a w
        (hit : CompleteCall (Invocation.actionValidators ⟨old,log,memo,budget⟩ d check b) b key request s t call a w),
        CallFrame d check ⟨old,log,memo,budget⟩ b call a w hit.returns) :
      LocalExecution d check m root old memo (.selection result.1) xs u t
        (vs ++ actionCompleteVisits d ⟨old,log,memo,budget⟩ check b key request s)
  | publish {b xs key u s t result vs} (prior : LocalExecution d check m root old memo (.selection b) xs u s vs)
      (log : IO.Ref (Array Json)) (budget : Nat)
      (frame : Invocation.ActionTraceFrame d ⟨old,log,memo,budget⟩ check b)
      (ran : Selection.publishM (Invocation.actionValidators ⟨old,log,memo,budget⟩ d check b) b key s = .ok result t)
      (laws : PublicationLaws old d.providers check m memo)
      (frames : ∀ call a w
        (hit : PublishCall (Invocation.actionValidators ⟨old,log,memo,budget⟩ d check b) b key s t call a w),
        CallFrame d check ⟨old,log,memo,budget⟩ b call a w hit.returns) :
      LocalExecution d check m root old memo (.selection result.book) (published b key result xs) u t
        (vs ++ actionPublishVisits d ⟨old,log,memo,budget⟩ check b key s)

theorem LocalExecution.timeline {d check m root old memo state xs u t vs}
    (run : LocalExecution d check m root old memo state xs u t vs) : Timeline d u t vs := by
  induction run with
  | acceptance | selection => exact .nil .same
  | gap _ later ih => simpa only [List.append_nil] using ih.append (.nil later)
  | change _ _ ran _ _ ih => exact ih.append (worker_switch_timeline d ran)
  | resume _ _ ran _ _ ih => exact ih.append (worker_resume_timeline d ran)
  | receive _ _ ih | detach _ _ ih | configure _ _ ih => exact ih
  | selectionMode _ ran ih | acceptanceMode _ ran ih =>
    simpa only [List.append_nil] using ih.append (.nil (d.lock.mode_history ran))
  | complete _ _ _ frame ran _ ih => exact ih.append (action_complete_timeline d frame ran)
  | publish _ _ _ frame ran _ _ ih => exact ih.append (action_publish_timeline d frame ran)

@[expose] def LocalSupported (d : Deployment) (check : NU8Acceptance.ActionCheck) (m : Meaning)
    (root : Path) (x : Publication) :=
  (∀ e ∈ x.entries, d.Paid e) ∧ (¬ TranscriptBad x.events → LocalValid d check m root x)

private def MachineSound (d : Deployment) (check : NU8Acceptance.ActionCheck) (m : Meaning) (root : Path)
    (old : BranchProbe.Providers) (memo : Option (IO.Ref ProtocolSinsemilla.Memo)) : Machine → Prop
  | .acceptance c => Fidelity (selectedMeaning d.providers check m) (embed root.state) ∧
      AcceptanceHistory d check m root c.active
  | .selection b => HistoryRoot d.providers check m root ∧ SelectedBook d check old memo root b

private theorem keepAcceptance {d check m root old memo c xs keys inputs s t out log}
    {seen : List (LivePath.CheckReturn (actionCheck d check log))}
    (h : MachineSound d check m root old memo (.acceptance c))
    (previous : ∀ x ∈ xs, LocalSupported d check m root x)
    (ran : LivePath.Command (actionCheck d check log) c keys inputs s t out seen)
    (laws : Exchanges d.providers check m)
    (frames : ∀ r ∈ seen, ActionInterpreted (d := d) r.returned) :
    MachineSound d check m root old memo (.acceptance out.published) ∧
      ∀ x ∈ issued out xs, LocalSupported d check m root x := by
  have after := h.2.command ran laws frames
  refine ⟨⟨h.1,after⟩,?_⟩
  unfold issued
  split
  · intro x mem
    rcases List.mem_cons.mp mem with rfl | earlier
    · exact ⟨after.paid,after.inventory h.1⟩
    · exact previous x earlier
  · exact previous

private theorem LocalExecution.sound {d check m root old memo state xs u t vs}
    (run : LocalExecution d check m root old memo state xs u t vs) :
    MachineSound d check m root old memo state ∧ ∀ x ∈ xs, LocalSupported d check m root x := by
  induction run with
  | acceptance initial => exact ⟨⟨initial,.start⟩,by simp⟩
  | selection limits same initial =>
    subst root
    refine ⟨⟨initial,.start,?_⟩,by simp⟩
    intro tip mem
    simp only [Selection.start,List.mem_singleton] at mem
    subst tip
    exact .start
  | gap _ _ ih | acceptanceMode _ _ ih => exact ih
  | change _ _ ran laws frames ih => exact keepAcceptance ih.1 ih.2 (LivePath.switch_trace ran).choose_spec laws frames
  | resume _ _ ran laws frames ih => exact keepAcceptance ih.1 ih.2 (LivePath.resume_trace ran).choose_spec laws frames
  | receive _ ran ih => exact ⟨⟨ih.1.1,ih.1.2.receive ran⟩,ih.2⟩
  | detach _ ran ih => exact ⟨⟨ih.1.1,ih.1.2.detach ran⟩,ih.2⟩
  | configure _ _ ih | selectionMode _ _ ih => exact ⟨⟨ih.1.1,ih.1.2.reframe rfl rfl rfl⟩,ih.2⟩
  | complete _ _ _ _ ran frames ih => exact ⟨⟨ih.1.1,ih.1.2.complete ran frames⟩,ih.2⟩
  | publish _ _ _ _ ran laws frames ih =>
    refine ⟨⟨ih.1.1,ih.1.2.publish ran frames⟩,?_⟩
    unfold published
    split
    · rename_i ok
      intro x mem
      rcases List.mem_cons.mp mem with rfl | earlier
      · exact ih.1.2.publication laws ih.1.1 ran frames ok
      · exact ih.2 x earlier
    · exact ih.2

theorem LocalExecution.supported {d check m root old memo state xs u t vs}
    (run : LocalExecution d check m root old memo state xs u t vs) {x : Publication} (hit : x ∈ xs) :
    LocalSupported d check m root x := run.sound.2 x hit

theorem LocalExecution.authorized {d check m root old memo b xs u s t vs key result}
    (prior : LocalExecution d check m root old memo (.selection b) xs u s vs)
    (log : IO.Ref (Array Json)) (budget : Nat)
    (frame : Invocation.ActionTraceFrame d ⟨old,log,memo,budget⟩ check b)
    (ran : Selection.publishM (Invocation.actionValidators ⟨old,log,memo,budget⟩ d check b) b key s = .ok result t)
    (laws : PublicationLaws old d.providers check m memo)
    (frames : ∀ call a w
      (hit : PublishCall (Invocation.actionValidators ⟨old,log,memo,budget⟩ d check b) b key s t call a w),
      CallFrame d check ⟨old,log,memo,budget⟩ b call a w hit.returns)
    (ok : result.status = .published) (safe : ¬ TranscriptBad (Publication.events (.selection b key result))) :
    SelectionValid d check m b key result := by
  exact ((prior.publish log budget frame ran laws frames).supported (x := .selection b key result)
    (by simp [published,ok])).2 safe

theorem LocalExecution.accepted {d check m root old memo c xs u t vs}
    (run : LocalExecution d check m root old memo (.acceptance c) xs u t vs)
    (safe : ¬ TranscriptBad (LivePath.batch c.active)) : AcceptanceValid d check m root c.active :=
  run.sound.1.2.inventory run.sound.1.1 safe

open NU8BatchOwner (Charge)

@[expose] def ActionVisitFrames {d : Deployment} {check} (vs : List (ActionVisit d check)) : Prop :=
  ∀ v ∈ vs, ActionFailureFrame d check v.session v.log v.q v.start

/-- All visits count, including an audit result, a negative aggregate with
fallback, and any visit whose answer never entered a retained edge. -/
inductive ActionVisitCharges (d : Deployment) (check : NU8Acceptance.ActionCheck) :
    List (ActionVisit d check) → List Charge → Prop where
  | nil : ActionVisitCharges d check [] []
  | cons {v : ActionVisit d check} {vs xs ys}
      (frame : ActionFailureFrame d check v.session v.log v.q v.start)
      (own : CommandCharges d (reachedActionWorkerWire frame) xs)
      (later : ActionVisitCharges d check vs ys) : ActionVisitCharges d check (v :: vs) (xs ++ ys)

theorem action_timeline_accounted {d : Deployment} {check s t} {vs : List (ActionVisit d check)}
    (flow : Timeline d s t vs) (frames : ActionVisitFrames vs) :
    ∃ cs, ActionVisitCharges d check vs cs ∧ (d.lock.state s).Charges (d.lock.state t) cs := by
  induction flow with
  | nil gap => exact ⟨[],.nil,.empty gap⟩
  | @cons _ _ _ hit gap tail ih =>
    have frame := frames hit List.mem_cons_self
    obtain ⟨xs,actual,fresh⟩ := (action_worker_wire_timeline frame hit.returned).charges frame
    obtain ⟨ys,rest,last⟩ := ih (fun v mem => frames v (List.mem_cons_of_mem _ mem))
    exact ⟨xs ++ ys,.cons frame actual rest,(fresh.frame gap .same).append last⟩

theorem LocalExecution.charges {d check m root old memo state xs u t vs}
    {session : OwnedSession cap} {path : session.Coordinates}
    (run : LocalExecution d check m root old memo state xs u t vs) (closed : Closed d path)
    (frames : ActionVisitFrames vs) (rest : OwnerContinues d t d.last) :
    ∃ cs, ActionVisitCharges d check vs cs ∧ (d.lock.state u).Charges (d.lock.state t) cs ∧
      ∀ c ∈ cs, ∃ e : OwnedEntry, path.entries[c.ticket.sequence]? = some e ∧ e.request = c.request := by
  obtain ⟨cs,observed,debits⟩ := action_timeline_accounted run.timeline frames
  exact ⟨cs,observed,debits,fun c mem => closed.charged rest (debits.issued c mem).2⟩

/-- A refused attempt can retain no certificate, but its reservations
still precede every charge of the retry on the same closed owner. -/
theorem action_retry_charges {d : Deployment} {check} {session : OwnedSession cap}
    {path : session.Coordinates} (closed : Closed d path) {u v w t}
    {before after : List (ActionVisit d check)}
    (first : Timeline d u v before) (firstFrames : ActionVisitFrames before)
    (between : OwnerContinues d v w)
    (retry : Timeline d w t after) (retryFrames : ActionVisitFrames after)
    (rest : OwnerContinues d t d.last) :
    ∃ xs ys, ActionVisitCharges d check before xs ∧ ActionVisitCharges d check after ys ∧
      (∀ a ∈ xs, ∀ b ∈ ys, a.ticket.sequence < b.ticket.sequence) ∧
      ∀ c ∈ xs ++ ys, ∃ e : OwnedEntry, path.entries[c.ticket.sequence]? = some e ∧ e.request = c.request := by
  obtain ⟨xs,prior,left⟩ := action_timeline_accounted first firstFrames
  obtain ⟨ys,fresh,right⟩ := action_timeline_accounted retry retryFrames
  have joint := (left.frame .same between).append right
  exact ⟨xs,ys,prior,fresh,(List.pairwise_append.mp joint.ordered).2.2,
    fun c mem => closed.charged rest (joint.issued c mem).2⟩

theorem LocalExecution.refusedSwitch {d check m root old memo c xs u s vs keys inputs out t}
    (prior : LocalExecution d check m root old memo (.acceptance c) xs u s vs) (log : IO.Ref (Array Json))
    (ran : Retained.switchM (actionCheck d check log) c keys inputs s = .ok out t)
    (laws : Exchanges d.providers check m) (failure : out.failure ≠ none) :
    out.published.active = c.active ∧
      LocalExecution d check m root old memo (.acceptance out.published) xs u t
        (vs ++ workerSwitchVisits d (ActionWorker d check) log c keys inputs s) := by
  have restore : ∀ seen, LivePath.Command (actionCheck d check log) c keys inputs s t out seen →
      out.published.active = c.active ∧ seen = [] := by
    intro seen trace
    cases trace with
    | refused _ same => exact ⟨same,rfl⟩
    | accepted _ _ success _ _ => exact (failure success).elim
  obtain ⟨same,noneSeen⟩ := restore _ (LivePath.switch_trace ran).choose_spec
  refine ⟨same,?_⟩
  have keep : issued out xs = xs := by simp [issued,failure]
  rw [← keep]
  exact prior.change log ran laws (by simp [noneSeen])

/-- The probability experiment ranges over actual local acceptance and
selection commands compatible with the complete owner trace. The failed
and abandoned work remains part of that trace even when no edge points to
it. -/
@[expose] def LocalIncorrect (m : Meaning) {session : OwnedSession cap} (path : session.Coordinates) : Prop :=
  ∃ (d : Deployment) (check : NU8Acceptance.ActionCheck) (root : Path) (old : BranchProbe.Providers)
    (memo : Option (IO.Ref ProtocolSinsemilla.Memo)) (state : Machine) (xs : List Publication)
    (u t : World) (vs : List (ActionVisit d check)), Closed d path ∧
      LocalExecution d check m root old memo state xs u t vs ∧ IncorrectPublication xs (LocalValid d check m root)

theorem LocalExecution.incorrect {d check m root old memo state xs u t vs}
    {session : OwnedSession cap} {path : session.Coordinates}
    (run : LocalExecution d check m root old memo state xs u t vs) (closed : Closed d path)
    {x : Publication} (mem : x ∈ xs) (wrong : ¬ LocalValid d check m root x) : LocalIncorrect m path :=
  ⟨d,check,root,old,memo,state,xs,u,t,vs,closed,run,x,mem,wrong⟩

theorem local_incorrect_bad {m} {session : OwnedSession cap} {path : session.Coordinates}
    (wrong : LocalIncorrect m path) : TranscriptBad path.observations := by
  obtain ⟨d,check,root,old,memo,state,xs,u,t,vs,closed,run,x,mem,wrong⟩ := wrong
  obtain ⟨paid,valid⟩ := run.supported mem
  have bad : TranscriptBad x.events := Classical.byContradiction fun safe => wrong (valid safe)
  obtain ⟨o,seen,bad⟩ := bad
  obtain ⟨e,found,rfl⟩ := List.mem_map.mp seen
  exact ⟨_,(closed.embedded (paid e found)).2,bad⟩

theorem local_worker_error_le (m : Meaning) (s : OwnedSession cap) {δ μ : ℚ}
    (entropy : 0 ≤ δ) (transport : 0 ≤ μ) (coupling : s.Law δ μ) :
    s.pathProbability (LocalIncorrect m) ≤ min 1 ((cap : ℚ) * (1 / (coefficientSpace : ℚ) + δ + μ)) :=
  (s.pathProbability_mono fun _ => local_incorrect_bad).trans (s.path_bad_le entropy transport coupling)

inductive LocalLifetimeError (m : Meaning) : {limits : List SessionLimits} → {s : SequentialSessions limits} →
    s.Coordinates → Prop where
  | now {limit : SessionLimits} {s : OwnedSession limit.cap} {next : s.Coordinates → SequentialSessions rest}
      {path : s.Coordinates} (wrong : LocalIncorrect m path) (tail : (next path).Coordinates) :
      LocalLifetimeError m (.start path tail)
  | later {limit : SessionLimits} {s : OwnedSession limit.cap} {next : s.Coordinates → SequentialSessions rest}
      (path : s.Coordinates) {tail : (next path).Coordinates} (wrong : LocalLifetimeError m tail) :
      LocalLifetimeError m (.start path tail)

theorem local_worker_lifetime_error_le (m : Meaning) (s : SequentialSessions limits) (law : s.Law) :
    s.probability (LocalLifetimeError m) ≤ min 1 (limits.map SessionLimits.errorCap).sum := by
  refine le_min (s.probability_le_one _) ((s.probability_mono ?_).trans (s.bad_le_sum law))
  intro path wrong
  clear law
  induction wrong with
  | now wrong tail =>
    obtain ⟨o,seen,bad⟩ := local_incorrect_bad wrong
    exact ⟨o,List.mem_append_left _ seen,bad⟩
  | later head wrong ih =>
    obtain ⟨o,seen,bad⟩ := ih
    exact ⟨o,List.mem_append_right _ seen,bad⟩

end Zcash.Runtime.NU8LocalAction
