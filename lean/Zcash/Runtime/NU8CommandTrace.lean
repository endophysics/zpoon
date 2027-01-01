module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Experimental.NU8.Selection.Path
import all Zcash.Runtime.NU8Selection
import all Zcash.Runtime.NU8OrdinaryReadback
import all Zcash.Runtime.NU8RedJubjubPublication
public import Zcash.Runtime.NU8WorkerLedger
import all Zcash.Runtime.NU8LocalActionSelected
public import Zcash.Runtime.NU8LocalActionSelected

public section
namespace Zcash.Runtime.NU8BatchPublication
open Lean Zcash.Experimental.NU8 Acceptance
open Zcash.Runtime.Historical

abbrev Worker := Nat → IO.Ref (Array Json) → Retained.Checker IO

/-- One complete invocation of the selected worker, including a refusal.
The worlds are the worker's own endpoints, excluding selector supervision. -/
structure Visit (d : Deployment) (worker : Worker := selectedAttempt d.providers) where
  session : Nat
  log : IO.Ref (Array Json)
  q : Scope
  start : World
  finish : World
  result : Except Failure (Ready q)
  returned : worker session log q start = .ok result finish

abbrev OwnerContinues (d : Deployment) (s t : World) :=
  (d.lock.state s).Continues (d.lock.state t)

/-- Serialize the selected calls between command endpoints. Every gap is an
owner continuation, even if the command made no selected calls. Facts about
the interior of each visit are supplied separately by worker readback. -/
inductive Timeline (d : Deployment) {worker : Worker} : World → World → List (Visit d worker) → Prop where
  | nil : OwnerContinues d s t → Timeline d s t []
  | cons {hit : Visit d worker} : OwnerContinues d s hit.start →
      Timeline d hit.finish t rest → Timeline d s t (hit :: rest)

theorem Timeline.prepend {d s u t worker} {visits : List (Visit d worker)} (gap : OwnerContinues d s u)
    (tail : Timeline d u t visits) : Timeline d s t visits := by
  cases tail with
  | nil after => exact .nil (gap.trans after)
  | cons before rest => exact .cons (gap.trans before) rest

theorem Timeline.append {d u v w worker} {xs ys : List (Visit d worker)} (first : Timeline d u v xs)
    (second : Timeline d v w ys) : Timeline d u w (xs ++ ys) := by
  induction first with
  | nil gap => exact second.prepend gap
  | cons gap _ ih => exact .cons gap (ih second)

/-- Only the selector's actual non-owning effects need a frame. The historical
arm includes its own provider clock, optional local tree memo and diagnostics;
its runtime adapter does not invoke the modern selected worker. Only the
supervised modern arm runs a trailing Sapling confirmation. -/
structure Invocation.TraceFrame (d : Deployment) (i : Invocation) (b : Selection.Book) : Prop where
  historical : ∀ {session c x s t result},
    (i.validators d b).historical session c x s = .ok result t → OwnerContinues d s t
  confirmation : ∀ {monitor : NoteTree.Supervision} {s t},
    d.providers.scripts.pq.mode.localHash = false →
    d.providers.sapling.supervision = some monitor → monitor.confirm s = .ok () t →
    OwnerContinues d s t

noncomputable section

/-- These projections read proof-level `IO` denotations, not replayed runtime
work. They are specified on normal command returns: outer `IO.Error`s are
not retained command outcomes. A nested `Except.error` is a visited worker. -/
private def workerVisits (d : Deployment) (worker : Worker) (session : Nat) (log : IO.Ref (Array Json))
    (q : Scope) (s : World) : List (Visit d worker) :=
  match eq : worker session log q s with
  | .ok result t => [⟨session,log,q,s,t,result,eq⟩]
  | .error _ _ => []

private theorem worker_visits {d : Deployment} {worker : Worker} {session log q s t result}
    (ran : worker session log q s = .ok result t) :
    workerVisits d worker session log q s = [⟨session,log,q,s,t,result,ran⟩] := by
  unfold workerVisits
  split
  · rename_i result' t' eq
    obtain ⟨rfl,rfl⟩ := EST.Out.ok.inj (eq.symm.trans ran)
    rfl
  · rename_i e w eq
    rw [eq] at ran
    cases ran

private theorem worker_timeline {d : Deployment} {worker : Worker} {session log q s u t result}
    (ran : worker session log q s = .ok result u)
    (gap : OwnerContinues d u t) : Timeline d s t (workerVisits d worker session log q s) := by
  rw [worker_visits ran]
  exact .cons .same (.nil gap)

private def routedVisits (d : Deployment) (worker : Worker)
    (session budget : Nat) (log : IO.Ref (Array Json)) (q : Scope) (s : World) : List (Visit d worker) :=
  if q.input.job ≥ budget then []
  else if d.providers.scripts.pq.mode.localHash then workerVisits d worker session log q s
  else match d.providers.sapling.supervision with
    | none => []
    | some _ => workerVisits d worker session log q s

private theorem routed_timeline {d session budget log q s t result} {worker : NoteTree.Backend → Worker}
    (confirm : ∀ {monitor : NoteTree.Supervision} {s t},
      d.providers.scripts.pq.mode.localHash = false →
      d.providers.sapling.supervision = some monitor → monitor.confirm s = .ok () t → OwnerContinues d s t)
    (ran : ((do
      if q.input.job ≥ budget then return .error (Zcash.Experimental.NU8.Acceptance.attemptQuota q.input.job budget)
      if d.providers.scripts.pq.mode.localHash then return ← worker d.providers.sapling session log q
      NU8Selection.withTree d.providers.sapling (fun _ => none) q.input.job log
        (fun b => worker b session log q)) : IO (Except Failure (Ready q))) s = .ok result t) :
    Timeline d s t (routedVisits d (worker d.providers.sapling) session budget log q s) := by
  by_cases cap : q.input.job ≥ budget
  · simp only [cap,↓reduceIte] at ran
    cases ran
    simp only [routedVisits,cap,↓reduceIte]
    exact .nil .same
  · simp only [cap,↓reduceIte] at ran
    cases localMode : d.providers.scripts.pq.mode.localHash
    · simp only [localMode,Bool.false_eq_true,↓reduceIte] at ran
      unfold NU8Selection.withTree at ran
      cases configured : d.providers.sapling.supervision with
      | none => simp only [configured] at ran; cases ran
      | some monitor =>
        simp only [configured] at ran
        obtain ⟨_,u,entered,after⟩ := returned_bind ran
        obtain ⟨⟨⟩,_,confirmed,ret⟩ := returned_bind after
        cases ret
        simp only [routedVisits,cap,localMode,Bool.false_eq_true,↓reduceIte,configured]
        exact worker_timeline entered (confirm localMode configured confirmed)
    · simp only [localMode,↓reduceIte] at ran
      simp only [routedVisits,cap,localMode,↓reduceIte]
      exact worker_timeline ran .same

/-- Observe each invocation of the installed checker before branching on its
result. In particular the terminal refusal has already been observed. -/
private def replayVisits {d : Deployment} {worker : Worker} {C X E : Type} {Checked : C → X → Type}
    (check : (c : C) → (x : X) → IO (Except E (Checked c x)))
    (install : {c : C} → {x : X} → Checked c x → C)
    (project : C → X → World → List (Visit d worker)) (c : C) (inputs : List X) (s : World) :
    List (Visit d worker) :=
  match inputs with
  | [] => []
  | x :: xs => project c x s ++
    match check c x s with
    | .ok (.ok accepted) u => replayVisits check install project (install accepted) xs u
    | _ => []

private theorem replay_timeline {d : Deployment} {worker : Worker} {C X E : Type} {Checked : C → X → Type}
    {generation : C → Nat} {check : (c : C) → (x : X) → IO (Except E (Checked c x))}
    {install : {c : C} → {x : X} → Checked c x → C}
    {project : C → X → World → List (Visit d worker)}
    (observe : ∀ {c x s t result}, check c x s = .ok result t → Timeline d s t (project c x s))
    {c inputs progress s t result}
    (ran : Zcash.Chain.Retained.rebuildM generation check install c progress inputs s = .ok result t) :
    Timeline d s t (replayVisits check install project c inputs s) := by
  induction inputs generalizing c progress s t with
  | nil =>
    simp only [Zcash.Chain.Retained.rebuildM] at ran
    cases ran
    exact .nil .same
  | cons x xs ih =>
    simp only [Zcash.Chain.Retained.rebuildM] at ran
    obtain ⟨step,u,checked,rest⟩ := returned_bind ran
    cases step with
    | error e =>
      cases rest
      simpa only [replayVisits,checked,List.append_nil] using observe checked
    | ok accepted =>
      simpa only [replayVisits,checked] using (observe checked).append (ih rest)

private def retainedVisits (d : Deployment) (worker : Worker) (log : IO.Ref (Array Json)) :=
  replayVisits (RetainedCore.checkAt (worker d.handle.session log)) RetainedCore.install
    (fun c x => workerVisits d worker d.handle.session log (scope c.active.state.view c.generation x))

/-- The selected calls of a retained switch, in order, even if the switch
refuses after speculative validation. Rewind refusal has no selected calls. -/
def workerSwitchVisits (d : Deployment) (worker : Worker) (log : IO.Ref (Array Json)) (c : Retained.Controller)
    (keys : List Retained.Handle) (inputs : List Retained.Input) (s : World) : List (Visit d worker) :=
  match Retained.rewind c keys with
  | .error _ => []
  | .ok base => retainedVisits d worker log ⟨base,c.generation,c.session⟩ inputs s

def switchVisits (d : Deployment) := workerSwitchVisits d (selectedAttempt d.providers)

/-- A successful check is recorded before replay proceeds from its actual
post-world with the checked child as parent. -/
theorem switch_visits_next (d : Deployment) {log c keys input rest base s u}
    {ok : Ready (scope base.state.view c.generation input)}
    (cut : Retained.rewind c keys = .ok base)
    (ran : selectedAttempt d.providers d.handle.session log _ s = .ok (.ok ok) u) :
    switchVisits d log c keys (input :: rest) s =
      ⟨d.handle.session,log,_,s,u,.ok ok,ran⟩ ::
        switchVisits d log (RetainedCore.install (c := ⟨base,c.generation,c.session⟩) ok) [] rest u := by
  unfold switchVisits workerSwitchVisits
  rw [cut]
  have noCut (work : Retained.Controller) : Retained.rewind work [] = .ok work.active := rfl
  simp only [noCut,retainedVisits,replayVisits,RetainedCore.checkAt,ran,worker_visits ran,List.singleton_append]

/-- A failed check is the last visit, regardless of the unvisited suffix. -/
theorem switch_visits_stop (d : Deployment) {log c keys input rest base s t failure}
    (cut : Retained.rewind c keys = .ok base)
    (ran : selectedAttempt d.providers d.handle.session log (scope base.state.view c.generation input) s =
      .ok (.error failure) t) :
    switchVisits d log c keys (input :: rest) s = [⟨d.handle.session,log,_,s,t,.error failure,ran⟩] := by
  simp only [switchVisits,workerSwitchVisits,cut,retainedVisits,replayVisits,RetainedCore.checkAt,
    ran,worker_visits ran,List.append_nil]

/-- A stale pending token enters no selected call. A live one runs exactly
the same selected check as the singleton switch. -/
def workerResumeVisits (d : Deployment) (worker : Worker) (log : IO.Ref (Array Json)) (c : Retained.Controller)
    (p : Retained.Pending) (session generation : Nat) (input : Retained.Input) (s : World) : List (Visit d worker) :=
  if Retained.current c p session generation input then workerSwitchVisits d worker log c [] [input] s else []

def resumeVisits (d : Deployment) := workerResumeVisits d (selectedAttempt d.providers)

theorem worker_switch_timeline (d : Deployment) {worker : Worker} {log c keys inputs s t out}
    (ran : Retained.switchM (worker d.handle.session log) c keys inputs s = .ok out t) :
    Timeline d s t (workerSwitchVisits d worker log c keys inputs s) := by
  unfold Retained.switchM RetainedCore.switchM Zcash.Chain.Retained.switchM at ran
  cases cut : Retained.rewind c keys with
  | error e =>
    change RetainedCore.rewind c.session c.generation c.active keys = .error e at cut
    simp only [cut] at ran
    cases ran
    simp only [workerSwitchVisits,Retained.rewind,cut]
    exact .nil .same
  | ok base =>
    change RetainedCore.rewind c.session c.generation c.active keys = .ok base at cut
    simp only [cut] at ran
    obtain ⟨_,u,replayed,settled⟩ := returned_bind ran
    cases settled
    simp only [workerSwitchVisits,Retained.rewind,cut,retainedVisits]
    exact replay_timeline (check := RetainedCore.checkAt (worker d.handle.session log))
      (fun observed => worker_timeline observed .same) replayed

theorem switch_timeline (d : Deployment) {log c keys inputs s t out}
    (ran : Retained.switchM (selectedAttempt d.providers d.handle.session log) c keys inputs s = .ok out t) :
    Timeline d s t (switchVisits d log c keys inputs s) := worker_switch_timeline d ran

theorem worker_resume_timeline (d : Deployment) {worker : Worker} {log c p session generation input s t out}
    (ran : Retained.resumeM (worker d.handle.session log) c p session generation input s = .ok out t) :
    Timeline d s t (workerResumeVisits d worker log c p session generation input s) := by
  unfold Retained.resumeM RetainedCore.resumeM at ran
  by_cases live : Retained.current c p session generation input = true
  · change RetainedCore.current c p session generation input = true at live
    simp only [live,↓reduceIte] at ran
    simpa only [workerResumeVisits,Retained.current,live,↓reduceIte] using
      worker_switch_timeline d (keys := []) (inputs := [input]) ran
  · change ¬ RetainedCore.current c p session generation input = true at live
    simp only [live] at ran
    cases ran
    simp only [workerResumeVisits,Retained.current,live]
    exact .nil .same

theorem resume_timeline (d : Deployment) {log c p session generation input s t out}
    (ran : Retained.resumeM (selectedAttempt d.providers d.handle.session log) c p session generation input s =
      .ok out t) :
    Timeline d s t (resumeVisits d log c p session generation input s) := worker_resume_timeline d ran

private abbrev modernVisits (d : Deployment) (i : Invocation) (b : Selection.Book) (session : Nat) :=
  routedVisits d (selectedAttempt d.providers) session (b.current.generation + i.budget) i.log

private theorem modern_timeline {d : Deployment} {i b session q s t result}
    (frame : Invocation.TraceFrame d i b)
    (ran : (i.validators d b).modern session q s = .ok result t) :
    Timeline d s t (modernVisits d i b session q s) :=
  routed_timeline (worker := fun sapling => selectedAttempt {d.providers with sapling}) frame.confirmation ran

private def selectionVisit {d : Deployment} {worker : Worker}
    (modern : Nat → Scope → World → List (Visit d worker))
    (c : Selection.Controller) (x : Selection.Request) (s : World) : List (Visit d worker) :=
  match Selection.route c.active.image with
  | .ok .activation | .ok .modern =>
    if x.block.receipts.isEmpty then modern c.session (Selection.modernScope c x) s else []
  | _ => []

private theorem selection_timeline {d : Deployment} {worker : Worker} {v : Selection.Validators IO}
    {modern : Nat → Scope → World → List (Visit d worker)}
    (historicalFrame : ∀ {session c x s t result}, v.historical session c x s = .ok result t → OwnerContinues d s t)
    (observe : ∀ {session q s t result}, v.modern session q s = .ok result t → Timeline d s t (modern session q s))
    {c x s t result} (ran : Selection.checkM v c x s = .ok result t) :
    Timeline d s t (selectionVisit modern c x s) := by
  cases lane : Selection.route c.active.image with
  | error e =>
    simp only [Selection.checkM,lane] at ran
    cases ran
    simp only [selectionVisit,lane]
    exact .nil .same
  | ok phase =>
    cases phase with
    | historical =>
      simp only [Selection.checkM,lane] at ran
      obtain ⟨out,u,checked,after⟩ := returned_bind ran
      simp only [selectionVisit,lane]
      cases out <;> cases after <;> exact .nil (historicalFrame checked)
    | activation | modern =>
      by_cases empty : x.block.receipts.isEmpty = true
      · simp only [Selection.checkM,lane,empty,↓reduceIte] at ran
        obtain ⟨out,u,checked,after⟩ := returned_bind ran
        simp only [selectionVisit,lane,empty,↓reduceIte]
        cases out <;> cases after <;> exact observe checked
      · simp only [Selection.checkM,lane,empty] at ran
        cases ran
        simp only [selectionVisit,lane,empty]
        exact .nil .same

/-- Completion checks at most one candidate. A stale owner, missing candidate
or historical validation never enters the selected worker. -/
private def projectedComplete {d : Deployment} {worker : Worker}
    (modern : Nat → Scope → World → List (Visit d worker)) (b : Selection.Book)
    (key : Selection.Owner) (request : Selection.Request) (s : World) : List (Visit d worker) :=
  match Selection.checkedAt b key request with
  | .error _ => []
  | .ok parent => selectionVisit modern (Selection.parentAt b parent) request s

def completeVisits (d : Deployment) (i : Invocation) (b : Selection.Book) :=
  projectedComplete (modernVisits d i b) b

/-- Reconstruct the timing of the selected worker inside the actual completed
selector command, including an ordinary command refusal. -/
private theorem projected_complete_timeline {d : Deployment} {worker : Worker} {v : Selection.Validators IO}
    {modern : Nat → Scope → World → List (Visit d worker)}
    (historical : ∀ {session c x s t result}, v.historical session c x s = .ok result t → OwnerContinues d s t)
    (observe : ∀ {session q s t result}, v.modern session q s = .ok result t → Timeline d s t (modern session q s))
    {b key request s t result} (ran : Selection.completeM v b key request s = .ok result t) :
    Timeline d s t (projectedComplete modern b key request s) := by
  unfold Selection.completeM at ran
  cases chosen : Selection.checkedAt b key request with
  | error e =>
    simp only [chosen] at ran
    cases ran
    simp only [projectedComplete,chosen]
    exact .nil .same
  | ok parent =>
    simp only [chosen] at ran
    obtain ⟨out,u,checked,after⟩ := returned_bind ran
    simp only [projectedComplete,chosen]
    cases out <;> cases after <;> exact selection_timeline historical observe checked

theorem complete_timeline (d : Deployment) {i : Invocation} {b key request s t result}
    (frame : Invocation.TraceFrame d i b)
    (ran : Selection.completeM (i.validators d b) b key request s = .ok result t) :
    Timeline d s t (completeVisits d i b key request s) :=
  projected_complete_timeline frame.historical (modern_timeline frame) ran

private def selectionSwitchVisits {d : Deployment} {worker : Worker} (v : Selection.Validators IO)
    (modern : Nat → Scope → World → List (Visit d worker)) (b : Selection.Book)
    (keys : List Nat) (inputs : List Selection.Request) (s : World) : List (Visit d worker) :=
  let c := b.current
  match Selection.rewind c.session c.generation c.active keys with
  | .error _ => []
  | .ok base => replayVisits (Selection.checkM v) Selection.install
    (selectionVisit modern) ⟨base,c.generation,c.session⟩ inputs s

private theorem selection_switch_timeline {d : Deployment} {worker : Worker} {v : Selection.Validators IO}
    {modern : Nat → Scope → World → List (Visit d worker)}
    (historical : ∀ {session c x s t result}, v.historical session c x s = .ok result t → OwnerContinues d s t)
    (observe : ∀ {session q s t result}, v.modern session q s = .ok result t → Timeline d s t (modern session q s))
    {b : Selection.Book} {keys inputs s t out} (ran : Selection.switchM v b.current keys inputs s = .ok out t) :
    Timeline d s t (selectionSwitchVisits v modern b keys inputs s) := by
  unfold Selection.switchM Zcash.Chain.Retained.switchM at ran
  cases cut : Selection.rewind b.current.session b.current.generation b.current.active keys with
  | error e =>
    simp only [cut] at ran
    cases ran
    simp only [selectionSwitchVisits,cut]
    exact .nil .same
  | ok base =>
    simp only [cut] at ran
    obtain ⟨_,u,replayed,settled⟩ := returned_bind ran
    cases settled
    simp only [selectionSwitchVisits,cut]
    exact replay_timeline (check := Selection.checkM v) (selection_timeline historical observe) replayed

/-- Exact selected calls of publication, excluding its nomination, stale
preflight and settlement. Historical checks contribute gaps, not visits. -/
private def projectedPublish {d : Deployment} {worker : Worker} (v : Selection.Validators IO)
    (modern : Nat → Scope → World → List (Visit d worker)) (b : Selection.Book)
    (key : Selection.Ticket) (s : World) : List (Visit d worker) :=
  match Selection.nominate b with
  | .error _ => []
  | .ok tip =>
    if key = Selection.ticket b tip then
      selectionSwitchVisits v modern b (Selection.handles b.current.active tip.path)
        (Selection.replacement b.current.active tip.path) s
    else []

def publishVisits (d : Deployment) (i : Invocation) (b : Selection.Book) :=
  projectedPublish (i.validators d b) (modernVisits d i b) b

private theorem projected_publish_timeline {d : Deployment} {worker : Worker} {v : Selection.Validators IO}
    {modern : Nat → Scope → World → List (Visit d worker)}
    (historical : ∀ {session c x s t result}, v.historical session c x s = .ok result t → OwnerContinues d s t)
    (observe : ∀ {session q s t result}, v.modern session q s = .ok result t → Timeline d s t (modern session q s))
    {b key s t result} (ran : Selection.publishM v b key s = .ok result t) :
    Timeline d s t (projectedPublish v modern b key s) := by
  unfold Selection.publishM at ran
  cases nominated : Selection.nominate b with
  | error e =>
    simp only [nominated] at ran
    cases ran
    simp only [projectedPublish,nominated]
    exact .nil .same
  | ok tip =>
    by_cases valid : key = Selection.ticket b tip
    · simp only [nominated,valid,↓reduceIte] at ran
      obtain ⟨_,u,switched,after⟩ := returned_bind ran
      cases after
      simpa only [projectedPublish,nominated,valid,↓reduceIte] using
        selection_switch_timeline historical observe switched
    · simp only [nominated,valid,↓reduceIte] at ran
      cases ran
      simp only [projectedPublish,nominated,valid,↓reduceIte]
      exact .nil .same

theorem publish_timeline (d : Deployment) {i : Invocation} {b key s t result}
    (frame : Invocation.TraceFrame d i b)
    (ran : Selection.publishM (i.validators d b) b key s = .ok result t) :
    Timeline d s t (publishVisits d i b key s) :=
  projected_publish_timeline frame.historical (modern_timeline frame) ran

abbrev ActionVisit (d : Deployment) (check : NU8Acceptance.ActionCheck) :=
  Visit d (NU8LocalAction.selectedActionAttempt d.providers check)

abbrev Invocation.actionValidators (i : Invocation) (d : Deployment) (check : NU8Acceptance.ActionCheck)
    (b : Selection.Book) :=
  NU8LocalAction.validators i.old d.providers check i.memo i.log (b.current.generation + i.budget)

structure Invocation.ActionTraceFrame (d : Deployment) (i : Invocation) (check : NU8Acceptance.ActionCheck)
    (b : Selection.Book) : Prop where
  historical : ∀ {session c x s t result},
    (i.actionValidators d check b).historical session c x s = .ok result t → OwnerContinues d s t
  confirmation : ∀ {monitor : NoteTree.Supervision} {s t},
    d.providers.scripts.pq.mode.localHash = false →
    d.providers.sapling.supervision = some monitor → monitor.confirm s = .ok () t → OwnerContinues d s t

private abbrev actionModernVisits (d : Deployment) (i : Invocation) (check : NU8Acceptance.ActionCheck)
    (b : Selection.Book) (session : Nat) :=
  routedVisits d (NU8LocalAction.selectedActionAttempt d.providers check) session
    (b.current.generation + i.budget) i.log

private theorem action_modern_timeline {d : Deployment} {i check b session q s t result}
    (frame : Invocation.ActionTraceFrame d i check b)
    (ran : (i.actionValidators d check b).modern session q s = .ok result t) :
    Timeline d s t (actionModernVisits d i check b session q s) :=
  routed_timeline (worker := fun sapling => NU8LocalAction.selectedActionAttempt {d.providers with sapling} check)
    frame.confirmation ran

def actionCompleteVisits (d : Deployment) (i : Invocation) (check : NU8Acceptance.ActionCheck) (b : Selection.Book) :=
  projectedComplete (actionModernVisits d i check b) b

def actionPublishVisits (d : Deployment) (i : Invocation) (check : NU8Acceptance.ActionCheck) (b : Selection.Book) :=
  projectedPublish (i.actionValidators d check b) (actionModernVisits d i check b) b

theorem action_complete_timeline (d : Deployment) {i check b key request s t result}
    (frame : Invocation.ActionTraceFrame d i check b)
    (ran : Selection.completeM (i.actionValidators d check b) b key request s = .ok result t) :
    Timeline d s t (actionCompleteVisits d i check b key request s) :=
  projected_complete_timeline frame.historical (action_modern_timeline frame) ran

theorem action_publish_timeline (d : Deployment) {i check b key s t result}
    (frame : Invocation.ActionTraceFrame d i check b)
    (ran : Selection.publishM (i.actionValidators d check b) b key s = .ok result t) :
    Timeline d s t (actionPublishVisits d i check b key s) :=
  projected_publish_timeline frame.historical (action_modern_timeline frame) ran

/-- Recover the worker endpoint before supervision from a successful return
of the full-local selector, without searching for an arbitrary equal `Ready`. -/
theorem Invocation.action_modern_returned {d : Deployment} {i : Invocation} {check b session q out s t}
    (ran : (i.actionValidators d check b).modern session q s = .ok (.ok out) t) :
    ∃ u, NU8LocalAction.selectedActionAttempt d.providers check session i.log q s = .ok (.ok out) u := by
  unfold Invocation.actionValidators NU8LocalAction.validators NU8Selection.authorizedValidators NU8Selection.validators at ran
  dsimp only at ran
  by_cases cap : q.input.job ≥ b.current.generation + i.budget
  · simp only [cap,↓reduceIte] at ran
    cases ran
  · simp only [cap,↓reduceIte] at ran
    exact NU8RedJubjub.default_modern_at ran

end
end Zcash.Runtime.NU8BatchPublication
