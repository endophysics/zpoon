import Zcash.Validator.Historical.Outcomes

namespace Zcash.Validator.Historical.Proofs

open Zcash.Chain.Historical Zcash.Chain.Historical.Branch
open Zcash.Runtime Zcash.Runtime.Historical Zcash.Runtime.Historical.BranchProbe
open Zcash.Validation.Historical
open WorkerReplay WorkerPublication WorkerAttempt WorkerDocument WorkerAuthorization
open Zcash.Runtime.Report

local macro "historical%" n:ident : term =>
  return Lean.mkIdent ((Lean.Name.num `_private.Zcash.Validator.Historical 0) ++
    `Zcash.Validator.Historical ++ n.getId.eraseMacroScopes)
local macro "unfoldHistoricalAt " n:ident " at " h:ident : tactic => do
  let id := Lean.mkIdent ((Lean.Name.num `_private.Zcash.Validator.Historical 0) ++
    `Zcash.Validator.Historical ++ n.getId.eraseMacroScopes)
  `(tactic| unfold $id:ident at $h:ident)
local macro "unfoldHistorical " n:ident : tactic => do
  let id := Lean.mkIdent ((Lean.Name.num `_private.Zcash.Validator.Historical 0) ++
    `Zcash.Validator.Historical ++ n.getId.eraseMacroScopes)
  `(tactic| unfold $id:ident)
local notation "handleCell" => (historical% Handle.cell)
local notation "handleKey" => (historical% Handle.key)

/-- Observable identity of a successful validation. This is a relation on
public values, not an operational definition of success. -/
structure RetainedSuccessor (x : Submission) (child : State) (r : Retained) : Prop where
  rank : r.rank = x.rank
  parent : r.parent = some x.parent
  source : r.source = some x.source
  state : r.state = child

private theorem failedStatus (f : Failure) :
    Selection.classify f ≠ .checked ∧ Selection.classify f ≠ .stale := by
  unfold Selection.classify
  split <;> (try (constructor <;> decide)) <;> split <;> (constructor <;> decide)

private theorem notCheckedBool {status : Selection.Status} (no : status ≠ .checked) :
    (status == .checked) = false := by cases status <;> first | contradiction | rfl

private theorem executeReadback {i x path spool failed ctx step s t budget}
    (received : ReceivedAt h i x path)
    (ran : TypedSelection.execute i.provider ctx spool failed i.run (checkWith x budget) s = .ok step t)
    (status : step.status = .checked) :
    ∃ checked, Returned (attemptWith i.provider (i.generation + budget) (configured i.provider false false)
        (parentController i path) (BranchProbe.LocalSource.candidate x.source)) (.ok checked) ∧
      step = TypedSelection.retained i.run x.rank checked := by
  let parent := parentController i path
  let raw := BranchProbe.LocalSource.candidate x.source
  let checker := attemptWith i.provider (i.generation + budget) (configured i.provider false false)
  let wrapped := persistAttempt ctx spool failed checker
  change TypedSelection.execute i.provider ctx spool failed i.run (.check x.rank raw (some budget)) s = _ at ran
  have splitRun := ran
  unfold TypedSelection.execute at splitRun
  change (Selection.completeM wrapped i.book x.rank raw >>= _) s = _ at splitRun
  obtain ⟨_,u,completed,_⟩ := returned_bind splitRun
  rw [Selection.completeM,checkedContext received] at completed
  obtain ⟨result,v,attempted,_⟩ := returned_bind completed
  change wrapped parent raw s = .ok result v at attempted
  cases result with
  | ok checked =>
    have exactStep := TypedSelection.execute_check (budget := some budget) (checkedContext received) attempted
    exact ⟨checked,persistAttempt_readback ⟨s,v,attempted⟩,(EST.Out.ok.inj (ran.symm.trans exactStep)).1⟩
  | error f =>
    have rejected := failedStatus f
    have exactStep := TypedSelection.execute_check_stopped (budget := some budget)
      (checkedContext received) rejected.2 rejected.1 attempted
    have stepEq := (EST.Out.ok.inj (ran.symm.trans exactStep)).1
    rw [stepEq] at status
    exact (rejected.1 status).elim

private theorem deliveredAt {memory mutex live ctx spool step saved s output}
    (service : FinishHost memory mutex live ctx spool step saved s output) :
    ∃ t, (historical% deliverSelection) live ctx spool step saved
        (selectedInstall live.actor.controller live.actor.selection step saved) s =
      .ok (finishActor live.actor ctx step saved output, outputDelivery output) t := by
  obtain ⟨t,reached,_,_⟩ := service.reached
  refine ⟨t,?_⟩
  unfoldHistorical deliverSelection
  change (match live.sink with
    | none => (pure (finishActor live.actor ctx step saved none, Outcome.Delivery.notRequested) :
        IO (Actor × Historical.Delivery))
    | some sink => do
      let ref ← IO.mkRef live.actor
      presentSelected sink publicSnapshot ref live.actor ctx spool 0 false (step,saved)
      let chosen : Actor ← ref.get
      pure (chosen, if chosen.last.any BranchProbe.Delivery.complete then .complete else .incomplete)) s = _
  cases mode : live.sink <;> cases output
  · obtain rfl : t = s := by simpa only [mode] using reached
    rfl
  · simp [mode] at reached
  · simp [mode] at reached
  · rename_i sink complete
    have ops : ∃ ref a b, IO.mkRef live.actor s = .mk ref a ∧
        OutputPrimitives sink publicSnapshot ref live.actor ctx spool step saved complete a b ∧
        (ref.get : IO Actor) b = .ok (finishActor live.actor ctx step saved (some complete)) t := by
      simpa only [mode] using reached
    obtain ⟨ref,a,b,alloc,send,read⟩ := ops
    simp only [bindIO, EST.bind, lifted alloc, send.ran, read, finishActor_has_delivery, pureIO]
    cases complete <;> rfl

set_option maxHeartbeats 850000 in
/-- Invert the sealed check at the submitted allowance, tying the returned token to the exact
worker result selected by that invocation. `Finalize` supplies reached
output primitives, not authorization or a validator return. -/
theorem validate_retained_readback {memory sdk root h i s t x path r budget}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (finish : Finalize memory s h i (checkWith x budget))
    (actual : validate h x budget s = .ok (.ok r) t) :
    ∃ checked : Checked (parentController i path) (BranchProbe.LocalSource.candidate x.source),
      Returned (attemptWith i.provider (i.generation + budget) (configured i.provider false false)
        (parentController i path) (BranchProbe.LocalSource.candidate x.source)) (.ok checked) ∧
      RetainedSuccessor x (recorded checked).after r := by
  obtain ⟨live,cell,coordinates,session,controller⟩ := current.storage
  unfold validate at actual
  unfoldHistoricalAt checkInput at actual
  obtain ⟨u,v,after,locked,ready,action⟩ := withLive_readback cell session actual
  obtain ⟨w,key,transfer⟩ := memory.sameKey (handleKey h) ready
  have owned : (historical% owns) h i.book x u = .ok true w := by
    unfoldHistorical owns
    have ptr : ((handleKey h).ptrEq ((historical% Submission.key) x) : IO Bool) u = .ok true w := by
      rw [received.key]; exact lifted key
    simp only [received.generation,received.revision,bindIO,EST.bind,ptr,beq_self_eq_true,
      Index.generation,Index.revision,pureIO,Bool.and_self]
  simp only [bindIO,EST.bind,owned,↓reduceIte,List.isEmpty_nil,Bool.not_true] at action
  unfoldHistoricalAt checked at action
  let answer := fun (_ : RawLive) (selected : SelectionProbe.Session) (step : SelectionProbe.Transition)
      (saved : Bool) (_ : Delivery) =>
    if saved then (historical% checkResult) h x budget selected step else .error (.operational .spool "mandatory spool")
  change (historical% perform) live i.run (checkWith x budget) answer w = .ok (after,.ok r) v at action
  unfoldHistoricalAt perform at action
  obtain ⟨spool,a,b,start,available,body⟩ := withAttempts_readback (memory.available_of transfer ready) action
  obtain ⟨failed,c,failedAt,first⟩ := memory.allocate available false .failed
  obtain ⟨diag,d,diagAt,_⟩ := memory.allocate (memory.available_of first available) (none : Option Document) .diagnostic
  let ctx : AttemptContext := ⟨RawLive.invocation live,[i.generation,i.revision],some (checkWith x budget).name,
    modeSeries (RawLive.provider live),diag⟩
  simp only [controller,bindIO,EST.bind,lifted failedAt,lifted diagAt] at body
  change (TypedSelection.runSealed (RawLive.provider live) ctx spool failed i.run (checkWith x budget) >>= _) d = _ at body
  obtain ⟨⟨step,saved⟩,e,sealed,post⟩ := returned_bind body
  have provider : RawLive.provider live = i.provider := (congrArg Index.provider coordinates).symm
  have invocation : RawLive.invocation live = i.invocation := (congrArg Index.invocation coordinates).symm
  have started : Started w i.provider i.invocation [i.generation,i.revision] (checkWith x budget) spool failed ctx d :=
    ⟨a,c,diag,start,failedAt,diagAt,by simp only [ctx,provider,invocation]⟩
  have exactSealed := provider ▸ sealed
  obtain ⟨output,service⟩ := finish w spool failed ctx d
    (SelectedLock.compared cell ⟨coordinates,session,controller⟩ locked key transfer)
    started (step,saved) e exactSealed
  obtain ⟨f,delivered⟩ := deliveredAt service
  change ((historical% deliverSelection) live ctx spool step saved
    (selectedInstall i.book.current (RawLive.actor live).selection step saved) >>= _) e = _ at post
  rw [← controller] at post
  simp only [bindIO,EST.bind,delivered] at post
  have route := (finishActor_coordinates (RawLive.actor live) ctx step saved output).2
  cases saved
  · cases chosen : (finishActor (RawLive.actor live) ctx step false output).selection <;>
      simp only [chosen,answer,pureIO] at post <;>
      cases (Prod.mk.inj (EST.Out.ok.inj post).1).2
  · have good : step.status = .checked := by
      cases chosen : (finishActor (RawLive.actor live) ctx step true output).selection with
      | none =>
        simp only [chosen,pureIO] at post
        cases (Prod.mk.inj (EST.Out.ok.inj post).1).2
      | some atBook =>
        simp only [chosen,pureIO] at post
        have callback := (Prod.mk.inj (EST.Out.ok.inj post).1).2
        change (historical% checkResult) h x budget atBook step = .ok r at callback
        unfoldHistoricalAt checkResult at callback
        split at callback
        · cases callback
        · by_contra refused
          have no := notCheckedBool refused
          simp only [no,Bool.false_eq_true,↓reduceIte] at callback
          change Except.error _ = .ok r at callback
          cases callback
    have sealedRun := exactSealed
    unfold TypedSelection.runSealed at sealedRun
    obtain ⟨startAt,doneAt,executed⟩ := (sealSelected_readback ⟨d,e,sealedRun⟩).1
    obtain ⟨checked,ran,rfl⟩ := executeReadback received executed good
    let next : SelectionProbe.Session := {i.run with book := {i.book with
      current := Branch.retire i.book.current, revision := i.revision + 1,
      tips := ⟨x.rank,(Branch.install checked).active⟩ :: i.book.tips}}
    have chosen : (finishActor (RawLive.actor live) ctx (TypedSelection.retained i.run x.rank checked) true output).selection = some next :=
      route.trans (acknowledgedSelection (live := live) (show (TypedSelection.retained i.run x.rank checked).next = some next from rfl))
    simp only [chosen,pureIO] at post
    have callback := (Prod.mk.inj (EST.Out.ok.inj post).1).2
    change (historical% atRank) h next.book x.rank = .ok r at callback
    unfoldHistoricalAt atRank at callback
    obtain ⟨_,registered,_⟩ := received.registered
    have parent : (next.book.notices.lookup x.rank).map (·.parent) = some x.parent := by
      change (i.book.notices.lookup x.rank).map (·.parent) = _
      rw [registered]; rfl
    have found : Selection.findTip next.book x.rank = some ⟨x.rank,(Branch.install checked).active⟩ := by
      simp [next,Selection.findTip]
    simp only [found,parent,pure,Except.pure] at callback
    obtain rfl := Except.ok.inj callback.symm
    exact ⟨checked,ran,⟨rfl,rfl,rfl,rfl⟩⟩

end Zcash.Validator.Historical.Proofs
