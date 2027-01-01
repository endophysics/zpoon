module

public import Zcash.Runtime.NU8SelectionSessionSource
public import Zcash.Runtime.NU8SelectionSessionWire
import all Zcash.Runtime.NU8SelectionSessionWire
import all Zcash.Runtime.NU8Selection
import all Init.System.IO
import all Init.System.ST

@[expose] public section

namespace Zcash.Runtime.NU8Capacity.Selection

open Lean Zcash.Chain.Historical Zcash.Experimental.NU8 Acceptance Resources.RouteCapacity
open Zcash.Experimental.NU8.Selection
open Zcash.Experimental.NU8.Selection.LiveBook (Call CompleteCall PublishCall)
open Zcash.Experimental.NU8.Parallel.SpendBatch (OwnedEntry)
open Zcash.Runtime.Historical NU8BatchPublication NU8MonetaryPublication

/-- Source descriptions can supply more than one check/plan/receive sequence,
and they can revisit any eligible track after a stale or stopped command.
The report and the operation have separate worlds. -/
structure SelectorInput where
  line : String
  width : Nat
  key : Owner
  full : Bool
  command : SelectorCommand

/-- Per-command source and effects at the reached spool entry. In particular
`publish` is a plan for dispatch from the common ancestor, not a returned
publication or an equality with an independently replayed session. -/
structure SelectorLineSource (e : Endpoint) (m : Meaning) (recipes : SourcePlan)
    (deterministic : Prop) (root : Branch.Path) (paid : OwnedEntry → Prop)
    (live : World → Prop) (state : NU8Selection.Session) (input : SelectorInput) (s : World) where
  host : Vector
  effects : NU8AttemptCapacity.Effects e.providers live
  frame : input.width ≤ host .inputFrameBytes
  check : ∀ rank original budget, input.command = .check rank original budget → input.key = owner state.book →
    SelectorCompletionSupply e m recipes deterministic effects host paid state.book input.key
      ⟨rank,⟨original,[]⟩⟩ budget s
  publish : ∀ claim budget saved, input.command = .publish claim budget → input.key = owner state.book →
    state.saved = some saved → claim = saved.owner → ¬ state.capacityRefused saved →
    SelectorPublishSupply e m recipes deterministic effects host paid root state.book saved budget input.line s
  mode : ∀ mode handle, input.command = .batchMode mode → input.key = owner state.book →
    state.batch = some handle → At (NU8BatchOwner.setMode handle mode) s (fun _ t => live t)

theorem SelectorLineSource.dispatch {e m recipes deterministic root paid live state input s}
    (source : SelectorLineSource e m recipes deterministic root paid live state input s) (initial : live s) :
    SelectorDispatch e state input.key s live input.command := by
  refine ⟨trivial,fun _ => trivial,trivial,fun _ _ _ _ => trivial,fun _ _ _ => trivial,?_,?_,source.mode⟩
  · intro rank original budget command owner
    exact ((source.check rank original budget command owner).run (root := root) initial).weaken fun _ _ h =>
      ⟨h.1,trivial,trivial⟩
  · intro claim budget saved command owner known same room
    exact ((source.publish claim budget saved command owner known same room).run initial).weaken fun _ _ h =>
      ⟨h.1,trivial,trivial⟩

/-- The measured source command identifies the parser, exact operation,
installed cell and immutable response at each step of the real iteration. -/
structure SelectorTurn (old : BranchProbe.Providers) (modern : NU8Acceptance.Providers)
    (action : Option NU8Acceptance.ActionCheck) (replay : NU8Prefix.Replay)
    (installed : IO.Ref NU8Selection.Session) (reader : Frames.Reader)
    (input : SelectorInput) (invocation : Nat) (state : NU8Selection.Session) (s : World)
    (next : NU8Selection.Session) (z : World) (observations : SelectorObservations) where
  atRead : World
  atLine : World
  readState : (installed.get : IO _) s = .ok state atRead
  readLine : reader.readMeasured atRead = .ok (.line input.line input.width) atLine
  attempts : Report.Attempts
  line : SelectorLineRun ⟨old,modern,action,attempts,none⟩ replay installed invocation input.width
    input.line input.key input.full input.command state atLine next z observations
  returned : NU8Selection.serveIteration replay installed old modern action id (fun _ => none) none reader
    invocation s = .ok (some (invocation+1)) z

/-- A proof trace for a source list. Each constructor stores the real read,
allocated spool, exact typed dispatch and actual `serveIteration` return.
The next command uses that returned world and installed value. -/
inductive SelectorSessionRun (old : BranchProbe.Providers) (modern : NU8Acceptance.Providers)
    (action : Option NU8Acceptance.ActionCheck) (replay : NU8Prefix.Replay)
    (installed : IO.Ref NU8Selection.Session) (reader : Frames.Reader) :
    List SelectorInput → Nat → NU8Selection.Session → World → NU8Selection.Session → World →
     (observations : SelectorObservations := .trivial) → Prop where
 | eof {state s t u z invocation observations}
      (readState : (installed.get : IO _) s = .ok state t)
      (readEOF : reader.readMeasured t = .ok .eof u)
      (readFinal : (installed.get : IO _) u = .ok state z) :
      SelectorSessionRun old modern action replay installed reader [] invocation state s state z observations
  | next {input tail invocation state s z exit final next observations}
      (turn : SelectorTurn old modern action replay installed reader input invocation state s next z observations)
      (later : SelectorSessionRun old modern action replay installed reader tail (invocation+1) next z final exit observations) :
      SelectorSessionRun old modern action replay installed reader (input :: tail) invocation state s final exit observations

theorem SelectorSessionRun.frames {old modern action replay installed reader commands invocation state s final exit observations}
    {post : NU8Selection.Session → World → Prop}
    (ran : SelectorSessionRun old modern action replay installed reader commands invocation state s final exit observations)
    (accepted : post final exit) :
    SelectorFrames (NU8Selection.serveIteration replay installed old modern action id (fun _ => none) none reader)
      installed post invocation s := by
  induction ran with
  | eof readState readEOF final => exact .eof (serveIteration_eof readState readEOF) ⟨_,_,final,accepted⟩
  | next turn _ ih => exact .next turn.returned (ih accepted)

/-- File, ref and output availability for one finite source prefix. The
invariant `ready` may track the owner and file cursor. It is reestablished
only after the real report and spool close, at the exact next world. -/
structure SelectorTransport (old : BranchProbe.Providers) (modern : NU8Acceptance.Providers)
    (action : Option NU8Acceptance.ActionCheck) (replay : NU8Prefix.Replay)
    (installed : IO.Ref NU8Selection.Session) (reader : Frames.Reader) (config : ExecutionConfig) where
  ready : List SelectorInput → Nat → NU8Selection.Session → World → Prop
  live : World → Prop
  wire : ∀ input tail invocation state s, ready (input :: tail) invocation state s →
    SelectorLine config input.line input.key input.full input.command
  readLine : ∀ input tail invocation state s, ready (input :: tail) invocation state s →
    ∃ t u, (installed.get : IO _) s = .ok state t ∧
      reader.readMeasured t = .ok (.line input.line input.width) u ∧ live u
  readEOF : ∀ invocation state s, ready [] invocation state s → ReadThroughEOF installed reader state s
  refs : NU8AttemptCapacity.References live
  report : ∀ input tail invocation state s, ready (input :: tail) invocation state s →
    ∀ atRead atLine, (installed.get : IO _) s = .ok state atRead →
    reader.readMeasured atRead = .ok (.line input.line input.width) atLine →
    ∀ attempts entered, AttemptSpoolOpened attempts atLine entered → live entered →
    SelectorReportEffects ⟨old,modern,action,attempts,none⟩ replay installed invocation input.width live
      state input.line entered
      (fun next delivered => At (discardSpool attempts) delivered (fun _ endAt => ready tail (invocation+1) next endAt))

/-- The measured prefix induces real loop frames while carrying a book
invariant derived at each occurrence, independently of transport readiness. -/
theorem SelectorTransport.run {old modern action replay installed reader config commands invocation state s}
    (host : SelectorTransport old modern action replay installed reader config)
    (selected : old.execution = some config)
    {keep : Book → Prop} {observations : SelectorObservations}
    (source : ∀ input tail invocation state s, host.ready (input :: tail) invocation state s → keep state.book →
      ∀ atRead atLine, (installed.get : IO _) s = .ok state atRead →
      reader.readMeasured atRead = .ok (.line input.line input.width) atLine →
      ∀ attempts entered, AttemptSpoolOpened attempts atLine entered → host.live entered →
      SelectorDispatch ⟨old,modern,action,attempts,none⟩ state input.key entered host.live input.command keep observations)
    (initial : host.ready commands invocation state s) (kept : keep state.book) :
    ∃ final exit, SelectorSessionRun old modern action replay installed reader commands invocation state s final exit observations ∧
      keep final.book := by
  induction commands generalizing invocation state s with
  | nil =>
    obtain ⟨t,u,z,read,eof,final⟩ := host.readEOF invocation state s initial
    exact ⟨state,z,.eof read eof final,kept⟩
  | cons input tail ih =>
    obtain ⟨t,u,read,line,live⟩ := host.readLine input tail invocation state s initial
    have reach := selector_serveLine (modern := modern) (memo := none) (action := action)
      (replay := replay) (installed := installed) (state := state) (invocation := invocation) (width := input.width)
      (post := fun next endAt => host.ready tail (invocation+1) next endAt)
      selected (host.wire input tail invocation state s initial) host.refs live
      (source input tail invocation state s initial kept t u read line)
      (host.report input tail invocation state s initial t u read line)
    obtain ⟨_,z,returned,rfl,attempts,next,⟨ran⟩,valid,ready⟩ := serveIteration_line read line reach
    obtain ⟨final,exit,rest,finalValid⟩ := ih ready valid
    exact ⟨final,exit,.next ⟨t,u,read,line,attempts,ran,returned⟩ rest,finalValid⟩

structure SelectorSessionHost (old : BranchProbe.Providers) (modern : NU8Acceptance.Providers)
    (action : Option NU8Acceptance.ActionCheck) (replay : NU8Prefix.Replay)
    (installed : IO.Ref NU8Selection.Session) (reader : Frames.Reader)
    (m : Meaning) (recipes : SourcePlan) (deterministic : Prop) (root : Branch.Path)
    (paid : OwnedEntry → Prop) (config : ExecutionConfig)
    extends SelectorTransport old modern action replay installed reader config where
  source : ∀ input tail invocation state s, ready (input :: tail) invocation state s →
    ∀ atRead atLine, (installed.get : IO _) s = .ok state atRead →
    reader.readMeasured atRead = .ok (.line input.line input.width) atLine →
    ∀ attempts entered, AttemptSpoolOpened attempts atLine entered → live entered →
    Nonempty (SelectorLineSource ⟨old,modern,action,attempts,none⟩ m recipes deterministic root paid live state input entered)

theorem SelectorSessionHost.run {old modern action replay installed reader m recipes deterministic root paid config
    commands invocation state s}
    (host : SelectorSessionHost old modern action replay installed reader m recipes deterministic root paid config)
    (selected : old.execution = some config) (initial : host.ready commands invocation state s) :
    ∃ final exit, SelectorSessionRun old modern action replay installed reader commands invocation state s final exit := by
  obtain ⟨final,exit,trace,_⟩ := host.toSelectorTransport.run (keep := fun _ => True) selected
    (fun input tail invocation state s before _ atRead atLine read line attempts entered spool alive => by
      obtain ⟨source⟩ := host.source input tail invocation state s before atRead atLine read line attempts entered spool alive
      exact source.dispatch alive) initial trivial
  exact ⟨final,exit,trace⟩

/-- Startup and EOF refer to the real worker, not a constructed replay of
its outputs. The startup bridge initializes the source input stream and
passes the actual initial spool/ref world to the finite-prefix induction. -/
theorem selector_worker_source_session
    {options : NU8Acceptance.WorkerOptions} {paths : NU8Acceptance.WorkerPaths}
    {height s m lines startup profileBytes raw} {live : World → Prop}
    (opening : WorkerOpening options startup profileBytes raw (some height) live)
    (history : opening.Prefix m lines paths)
    (services : SelectorWorkerServices opening paths s)
    (recipes : SourcePlan) (deterministic : Prop) (paid : OwnedEntry → Prop)
    (commands : List SelectorInput)
    (reports : ∀ setup replay, opening.Replayed m lines setup replay →
      ∀ session batch modern stream t, services.opened session batch modern stream t →
      let initial := selectorInitial replay session batch
      At (selectorStartupReport replay initial setup.providers) t (fun _ => services.opened session batch modern stream) ∧
      ∀ u, services.opened session batch modern stream u → At (IO.mkRef initial) u (fun installed z =>
        ∃ host : SelectorSessionHost setup.providers modern options.authorization.action replay installed stream
          m recipes deterministic replay.controller.active paid startup.config, host.ready commands 1 initial z)) :
    At (NU8Selection.runWorker options paths height id (fun _ => none)) s (fun returned _ =>
      ∃ (setup : NU8Prefix.ReplaySetup) (replay : NU8Prefix.Replay) (modern : NU8Acceptance.Providers)
        (installed : IO.Ref NU8Selection.Session) (stream : Frames.Reader) (session : Nat)
        (batch : Option NU8BatchOwner.Handle) (beginAt exit : World),
        opening.Replayed m lines setup replay ∧
        SelectorSessionRun setup.providers modern options.authorization.action replay installed stream commands 1
          (selectorInitial replay session batch) beginAt returned exit) := by
  apply selector_worker_local_complete opening history services
  intro setup replay checked session batch modern stream t started
  obtain ⟨printed,allocate⟩ := reports setup replay checked session batch modern stream t started
  refine ⟨printed,?_⟩
  intro u hu
  refine (allocate u hu).weaken ?_
  intro installed beginAt handoff
  obtain ⟨host,initial⟩ := handoff
  obtain ⟨final,exit,ran⟩ := host.run checked.1.1 initial
  exact ran.frames ⟨setup,replay,modern,installed,stream,session,batch,beginAt,exit,checked,ran⟩

end Zcash.Runtime.NU8Capacity.Selection
