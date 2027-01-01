module

public import Zcash.Runtime.NU8AcceptanceSessionTurn
public import Zcash.Runtime.NU8AcceptanceSessionInput
import all Zcash.Runtime.NU8AcceptanceSessionInput
import all Zcash.Runtime.NU8Acceptance
import all Zcash.Runtime.NU8AcceptanceReturn
import all Zcash.Runtime.Report
import all Init.System.IO
import all Init.System.ST

@[expose] public section

namespace Zcash.Runtime.NU8AcceptanceSession

open Lean Zcash.Experimental.NU8 Acceptance NU8Acceptance
open Zcash.Runtime.Historical
open Zcash.Runtime.NU8Capacity
open Zcash.Runtime.NU8AttemptCapacity (References observedWorker)
open Zcash.Runtime.NU8Capacity.AcceptanceWorker (InstallCell startupReport)
open Zcash.Runtime.NU8Capacity.Selection (AttemptSpoolOpened discardSpool)

structure Context where
  providers : Providers
  action : Option ActionCheck
  label : String
  replay : NU8Prefix.Replay
  past : Zcash.Chain.Historical.Branch.Path
  reader : Frames.Reader
  execution : Option ExecutionConfig

structure Cursor where
  installed : Retained.Controller × Option Retained.Pending
  invocation : Nat
  lookAhead : LookAhead
  remaining : List Frame

def Cursor.advance (c : Cursor) (input : CommandInput) (remaining : List Frame) (result : Result) : Cursor :=
  ⟨(result.outcome.published,result.pending),c.invocation + 1,input.2.2,remaining⟩

@[no_expose] def turnReport (cfg : Context) (before : Cursor) (input : CommandInput)
    (attempts : Report.Attempts) (result : Result) : IO Unit :=
  let c := before.installed.1
  let plan := if cfg.execution.isSome && c.generation != result.outcome.published.generation then
    acceptancePlan c input.1 result.outcome.progress else none
  reply cfg.label cfg.replay cfg.past result before.invocation input.2.1 cfg.providers.batch (some attempts) (plan := plan)

@[no_expose] def processTurn (cfg : Context) (cell : InstallCell) (before : Cursor) (input : CommandInput) : IO Unit :=
  Report.withAttempts fun attempts =>
    discard <| Report.publishThenReport (do
      let result ← operate (observedWorker cfg.providers cfg.action before.installed.1.session attempts cfg.execution)
        before.installed.1 before.installed.2 cfg.providers.batch input.1
      cell.set (result.outcome.published,result.pending)
      return result) (turnReport cfg before input attempts)

/-- The issued trace binds the semantic turn and its original inputs to the
    concrete spool and all publication boundaries. No frame is a premise of
    the public worker theorem. -/
structure RecordedTurn (cfg : Context) (judge : Judgment) (cell : InstallCell)
    (before after : Cursor) (s t : World) where
  input : CommandInput
  remaining : List Frame
  inputAt : World
  readAt : World
  entry : World
  worked : World
  installedAt : World
  reportedAt : World
  attempts : Report.Attempts
  result : Result
  visits : List (Visit (observedWorker cfg.providers cfg.action before.installed.1.session attempts cfg.execution))
  advanced : after = before.advance input remaining result
  readInstalled : (cell.get : IO _) s = .ok before.installed inputAt
  chosen : nextInput before.installed.1 before.remaining before.lookAhead = (some input,remaining)
  readInput : readInput cfg.reader before.installed.1 before.lookAhead inputAt = .ok (some input) readAt
  spool : AttemptSpoolOpened attempts readAt entry
  turn : SourceTurn judge (observedWorker cfg.providers cfg.action before.installed.1.session attempts cfg.execution)
    cfg.providers.batch before.installed.1 before.installed.2 entry input.1 result worked visits
  wrote : (cell.set (result.outcome.published,result.pending) : IO Unit) worked = .ok () installedAt
  replied : turnReport cfg before input attempts result installedAt = .ok () reportedAt
  disposed : discardSpool attempts reportedAt = .ok () t

/-- Chronological prefix of the actual acceptance endpoint. Rewind and refusal
    may remove installed edges, but the preceding command records survive. -/
inductive RecordedPrefix (cfg : Context) (judge : Judgment) (cell : InstallCell)
    (first : Cursor) (origin : World) : Cursor → World → Prop where
  | start : RecordedPrefix cfg judge cell first origin first origin
  | snoc (earlier : RecordedPrefix cfg judge cell first origin before s)
      (command : RecordedTurn cfg judge cell before after s t) :
      RecordedPrefix cfg judge cell first origin after t

theorem RecordedPrefix.ancestry {cfg judge cell first origin final t root}
    (history : RecordedPrefix cfg judge cell first origin final t)
    (initial : Ancestry judge root first.installed.1.active) :
    Ancestry judge root final.installed.1.active := by
  induction history with
  | start => exact initial
  | snoc _ command ih =>
    rw [command.advanced]
    exact command.turn.ancestry ih

/-- Actual EOF and final read from the installation cell. `last` retains any
    suspended token; the production return intentionally projects the controller. -/
structure RecordedSession (cfg : Context) (judge : Judgment) (first : Cursor)
    (origin : World) (returned : Retained.Controller) (t : World) : Prop where
  reached : ∃ (cell : InstallCell) (last : Cursor) (allocated reached inputAt eofAt : World),
    startupReport cfg.providers cfg.label cfg.replay cfg.past first.installed.1 cfg.execution origin = .ok () allocated ∧
    (IO.mkRef first.installed : IO InstallCell) allocated = .ok cell reached ∧
    RecordedPrefix cfg judge cell first reached last inputAt ∧ last.remaining = [] ∧
    ∃ readAt, (cell.get : IO _) inputAt = .ok last.installed readAt ∧
      readInput cfg.reader last.installed.1 last.lookAhead readAt = .ok none eofAt ∧
      (cell.get : IO _) eofAt = .ok last.installed t ∧ returned = last.installed.1

theorem RecordedSession.ancestry {cfg judge first origin returned t root}
    (record : RecordedSession cfg judge first origin returned t)
    (initial : Ancestry judge root first.installed.1.active) :
    Ancestry judge root returned.active := by
  obtain ⟨_,_,_,_,_,_,_,_,history,_,_,_,_,_,same⟩ := record.reached
  exact same.symm ▸ history.ancestry initial

abbrev CellRead (live : Position) (remaining : List Frame) (cell : InstallCell)
    (value : Retained.Controller × Option Retained.Pending) (s : World) : Prop :=
  At (cell.get : IO _) s (fun actual t => actual = value ∧ live remaining t)

/-- Host-only effects at their real invocation boundaries. Reports receive the
    controller the worker wrote, and cannot choose which controller is stored. -/
structure Host (cfg : Context) (live : Position) where
  refs : ∀ remaining, References (live remaining)
  input : ReaderService cfg.reader live
  initialized : ∀ remaining initial s, live remaining s →
    At (startupReport cfg.providers cfg.label cfg.replay cfg.past initial cfg.execution) s
      (fun _ t => live remaining t)
  opened : ∀ remaining value s cell t, (IO.mkRef value : IO InstallCell) s = .ok cell t →
    live remaining t → CellRead live remaining cell value t
  mode : ∀ remaining s h next, cfg.providers.batch = some h → live remaining s →
    At (NU8BatchOwner.setMode h next) s (fun _ t => live remaining t)
  report : ∀ before input remaining attempts result s, live remaining s →
    At (turnReport cfg before input attempts result) s (fun _ t => live remaining t)
  cleanup : ∀ remaining attempts s, live remaining s → At (discardSpool attempts) s (fun _ t => live remaining t)
  readBack : ∀ (cell : InstallCell) before input remaining attempts (result : Result) u v w z,
    (cell.set (result.outcome.published,result.pending) : IO Unit) u = .ok () v →
    turnReport cfg before input attempts result v = .ok () w → discardSpool attempts w = .ok () z →
    live remaining z → CellRead live remaining cell (result.outcome.published,result.pending) z
  eof : ∀ (cell : InstallCell) value look s u v,
    (cell.get : IO _) s = .ok value u → readInput cfg.reader value.1 look u = .ok none v →
    live [] v → CellRead live [] cell value v

/-- The installation cell is the one allocated by this invocation, initialized
    with its actual cut. -/
structure SessionStarted (cfg : Context) (first : Cursor) (origin : World)
    (cell : InstallCell) (entered : World) : Prop where
  allocated : ∃ atReport,
    startupReport cfg.providers cfg.label cfg.replay cfg.past first.installed.1 cfg.execution origin =
      .ok () atReport ∧
    (IO.mkRef first.installed : IO InstallCell) atReport = .ok cell entered

/-- Evidence available at dispatch, before doing any work in this command.
    It cannot be made from an arbitrary controller and a spool: the prior
    turns must lead from the startup cell to the live read, and the measured
    input (or carried lookahead) must route to this very command. -/
structure TurnEntry (cfg : Context) (judge : Judgment) (first : Cursor) (origin : World)
    (before : Cursor) (input : CommandInput) (remaining : List Frame)
    (attempts : Report.Attempts) (entry : World) : Prop where
  reached : ∃ (cell : InstallCell) (entered s inputAt readAt : World),
    SessionStarted cfg first origin cell entered ∧
    RecordedPrefix cfg judge cell first entered before s ∧
    (cell.get : IO _) s = .ok before.installed inputAt ∧
    nextInput before.installed.1 before.remaining before.lookAhead = (some input,remaining) ∧
    InputHead cfg.reader before.installed.1 before.remaining inputAt before.lookAhead (some input) readAt ∧
    readInput cfg.reader before.installed.1 before.lookAhead inputAt = .ok (some input) readAt ∧
    AttemptSpoolOpened attempts readAt entry

/-- Delivery is scoped both to a reached command of this invocation and to
    its checked private prefix. No pre-checked current turn or future
    command outcome is required. -/
abbrev EdgeDelivery (cfg : Context) (judge : Judgment) (live : Position)
    (first : Cursor) (origin : World) :=
  ∀ remaining (before : Cursor) (input : CommandInput) attempts entry,
    TurnEntry cfg judge first origin before input remaining attempts entry →
    ∀ c raw s, Demand judge (observedWorker cfg.providers cfg.action before.installed.1.session attempts cfg.execution)
      before.installed.1 before.installed.2 entry input.1 c raw s → live remaining s →
    At (observedWorker cfg.providers cfg.action before.installed.1.session attempts cfg.execution
      (scope c.active.state.view c.generation raw)) s
      (fun result t => live remaining t ∧ Verdict judge c raw result)

private theorem bind_assoc_io (x : IO α) (next : α → IO β) (last : β → IO γ) :
    ((x >>= next) >>= last) = (x >>= fun a => next a >>= last) := by
  funext s
  change EST.bind (EST.bind x next) last s = EST.bind x (fun a => EST.bind (next a) last) s
  cases h : x s <;> simp only [EST.bind,h]

private theorem pure_bind_io (a : α) (f : α → IO β) : (pure a >>= f : IO β) = f a := rfl

private theorem RecordedTurn.processed {cfg judge cell before after s t}
    (frame : RecordedTurn cfg judge cell before after s t) :
    processTurn cfg cell before frame.input frame.readAt = .ok () t := by
  obtain ⟨file,stats,a,allocatedFile,allocatedStats,exactSpool⟩ := frame.spool
  unfold processTurn Report.withAttempts
  apply bind_run allocatedFile
  let attempts : Report.Attempts := ⟨file,stats,16 * 1024 * 1024⟩
  change EST.bind (instMonadFinallyEIO._aux_1 _ (fun _ => discardSpool attempts)) _ a = _
  have observed : Report.publishThenReport (do
      let result ← operate (observedWorker cfg.providers cfg.action before.installed.1.session attempts cfg.execution)
        before.installed.1 before.installed.2 cfg.providers.batch frame.input.1
      cell.set (result.outcome.published,result.pending)
      return result) (turnReport cfg before frame.input attempts) frame.entry = .ok frame.result frame.reportedAt := by
    change frame.attempts = attempts at exactSpool
    rw [← exactSpool]
    unfold Report.publishThenReport
    simp only [bind_assoc_io,pure_bind_io]
    exact bind_run frame.turn.run (bind_run frame.wrote (bind_run frame.replied rfl))
  have completed : (do
      let fresh ← (IO.mkRef ({} : Report.AttemptStats) : IO _)
      discard <| Report.publishThenReport (do
        let result ← operate (observedWorker cfg.providers cfg.action before.installed.1.session
          ⟨file,fresh,16 * 1024 * 1024⟩ cfg.execution)
          before.installed.1 before.installed.2 cfg.providers.batch frame.input.1
        cell.set (result.outcome.published,result.pending)
        return result) (turnReport cfg before frame.input ⟨file,fresh,16 * 1024 * 1024⟩) : IO Unit) a =
          .ok () frame.reportedAt := by
    exact bind_run allocatedStats (bind_run observed rfl)
  have removed := frame.disposed
  rw [exactSpool] at removed
  change discardSpool attempts frame.reportedAt = .ok () t at removed
  simp only [EST.bind, instMonadFinallyEIO._aux_1, completed, removed]
  rfl

/-- If the sink fails, installation has already happened and the original
    report error escapes the invocation after spool cleanup. In particular,
    output delivery is not a predicate deciding whether the path was installed. -/
theorem processTurn.reportFailure {cfg judge cell before input attempts readAt entry result worked
    installedAt reportedAt t visits error}
    (opened : AttemptSpoolOpened attempts readAt entry)
    (turn : SourceTurn judge
      (observedWorker cfg.providers cfg.action before.installed.1.session attempts cfg.execution)
      cfg.providers.batch before.installed.1 before.installed.2 entry input.1 result worked visits)
    (written : (cell.set (result.outcome.published,result.pending) : IO Unit) worked = .ok () installedAt)
    (blocked : turnReport cfg before input attempts result installedAt = .error error reportedAt)
    (clean : discardSpool attempts reportedAt = .ok () t) :
    processTurn cfg cell before input readAt = .error error t := by
  obtain ⟨file,stats,a,allocFile,allocStats,rfl⟩ := opened
  let attempts : Report.Attempts := ⟨file,stats,16 * 1024 * 1024⟩
  change turnReport cfg before input attempts result installedAt = .error error reportedAt at blocked
  change discardSpool attempts reportedAt = .ok () t at clean
  let publication (selected : Report.Attempts) := Report.publishThenReport (do
      let out ← operate (observedWorker cfg.providers cfg.action before.installed.1.session selected cfg.execution)
        before.installed.1 before.installed.2 cfg.providers.batch input.1
      cell.set (out.outcome.published,out.pending)
      return out) (turnReport cfg before input selected)
  have failure : publication attempts entry = .error error reportedAt := by
    unfold publication Report.publishThenReport
    simp only [bind_assoc_io,pure_bind_io]
    exact bind_run turn.run (bind_run written (by
      change EST.bind (turnReport cfg before input attempts result) _ installedAt = _
      simp only [EST.bind,blocked]))
  let processing : IO Unit := do
    let fresh ← (IO.mkRef ({} : Report.AttemptStats) : IO _)
    discard <| publication ⟨file,fresh,16 * 1024 * 1024⟩
  have completed : processing a = .error error reportedAt := by
    unfold processing
    apply bind_run allocStats
    change EST.bind (publication attempts) _ entry = _
    simp only [EST.bind,failure]
  unfold processTurn Report.withAttempts
  apply bind_run allocFile
  change EST.bind (instMonadFinallyEIO._aux_1 processing (fun _ => discardSpool attempts)) _ a = _
  simp only [EST.bind,instMonadFinallyEIO._aux_1,completed,clean]

private theorem recordTurn {cfg judge live first origin cell entered before s inputAt input remaining readAt}
    (host : Host cfg live) (edges : EdgeDelivery cfg judge live first origin)
    (startup : SessionStarted cfg first origin cell entered)
    (prior : RecordedPrefix cfg judge cell first entered before s)
    (owned : (host.refs remaining).owns cell)
    (stored : (cell.get : IO _) s = .ok before.installed inputAt)
    (chosen : nextInput before.installed.1 before.remaining before.lookAhead = (some input,remaining))
    (head : InputHead cfg.reader before.installed.1 before.remaining inputAt before.lookAhead (some input) readAt)
    (read : readInput cfg.reader before.installed.1 before.lookAhead inputAt = .ok (some input) readAt)
    (initial : live remaining readAt) :
    ∃ after t, Nonempty (RecordedTurn cfg judge cell before after s t) ∧
      live remaining t ∧ CellRead live remaining cell after.installed t := by
  let refs := host.refs remaining
  obtain ⟨file,a,allocFile,ha⟩ := refs.alloc (none : Option (Except IO.Error
    (IO.FS.Handle × System.FilePath))) readAt initial
  obtain ⟨stats,entry,allocStats,he⟩ := refs.alloc ({} : Report.AttemptStats) a ha
  let attempts : Report.Attempts := ⟨file,stats,16 * 1024 * 1024⟩
  have opened : AttemptSpoolOpened attempts readAt entry := ⟨file,stats,a,allocFile,allocStats,rfl⟩
  have reached : TurnEntry cfg judge first origin before input remaining attempts entry :=
    ⟨cell,entered,s,inputAt,readAt,startup,prior,stored,chosen,head,read,opened⟩
  obtain ⟨result,worked,visits,turn,hw⟩ := SourceTurn.complete (command := input.1)
    (c := before.installed.1) (pending := before.installed.2)
    (edges remaining before input attempts entry reached) (host.mode remaining entry) he
  obtain ⟨⟨⟩,installedAt,wrote,hi⟩ := refs.write cell (result.outcome.published,result.pending) owned worked hw
  obtain ⟨⟨⟩,reportedAt,replied,hr⟩ := host.report before input remaining attempts result installedAt hi
  obtain ⟨⟨⟩,exit,disposed,hx⟩ := host.cleanup remaining attempts reportedAt hr
  exact ⟨before.advance input remaining result,exit,
    ⟨⟨input,remaining,inputAt,readAt,entry,worked,installedAt,reportedAt,attempts,result,visits,rfl,stored,
      chosen,read,opened,turn,wrote,replied,disposed⟩⟩,hx,host.readBack cell before input remaining attempts result
        worked installedAt reportedAt exit wrote replied disposed hx⟩

/-- The loop body uses the runtime's parser, assembler and checker and matches the
    `repeat` body of `NU8Acceptance.serve`. Cursor fields `installed` and
    `remaining` are proof indices, not inputs to runtime validation. -/
private def loopBody (cfg : Context) (cell : InstallCell) (_ : Unit) (loop : Nat × LookAhead) :
    IO (ForInStep (Nat × LookAhead)) := do
  let value ← cell.get
  let some input ← readInput cfg.reader value.1 loop.2 | return .done (loop.1,none)
  processTurn cfg cell ⟨value,loop.1,loop.2,[]⟩ input
  return .yield (loop.1 + 1,input.2.2)

private def loop (cfg : Context) (cell : InstallCell) (invocation : Nat) (look : LookAhead) : IO Retained.Controller := do
  let _ ← Lean.Loop.forIn ({} : Lean.Loop) (invocation,look) (loopBody cfg cell)
  return (← cell.get).1

private theorem loop.run {cfg judge live cell first origin entered before s}
    (host : Host cfg live) (edges : EdgeDelivery cfg judge live first origin)
    (startup : SessionStarted cfg first origin cell entered)
    (owned : ∀ remaining, (host.refs remaining).owns cell)
    (prior : RecordedPrefix cfg judge cell first entered before s)
    (stored : CellRead live before.remaining cell before.installed s) :
    At (loop cfg cell before.invocation before.lookAhead) s (fun returned z => live [] z ∧
      ∃ last entry readAt eofAt, RecordedPrefix cfg judge cell first entered last entry ∧ last.remaining = [] ∧
        (cell.get : IO _) entry = .ok last.installed readAt ∧
        readInput cfg.reader last.installed.1 last.lookAhead readAt = .ok none eofAt ∧
        (cell.get : IO _) eofAt = .ok last.installed z ∧ returned = last.installed.1) := by
  induction sizeEq : inputSize before.remaining before.lookAhead using Nat.strongRecOn generalizing before s with
  | ind size ih =>
    obtain ⟨_,u,got,rfl,alive⟩ := stored
    obtain ⟨_,v,read,rfl,ready,head⟩ :=
      readInput.reached (c := before.installed.1) (look := before.lookAhead) host.input alive
    cases h : nextInput before.installed.1 before.remaining before.lookAhead with
    | mk command remaining =>
      rw [h] at read ready head
      cases command with
      | none =>
        change readInput cfg.reader before.installed.1 before.lookAhead u = .ok none v at read
        change live remaining v at ready
        obtain ⟨rawDone,_,empty⟩ := nextInput.eof h
        have readEof := host.eof cell before.installed before.lookAhead s u v got read (empty ▸ ready)
        obtain ⟨_,z,reached,rfl,final⟩ := readEof
        refine ⟨_,z,?_,final,before,s,u,v,prior,rawDone,got,read,reached,rfl⟩
        unfold loop
        rw [Lean.Loop.forIn, repeatM.Internal.eq_of_monadTail, repeatM.body]
        unfold loopBody
        simp only [bind_assoc_io,pure_bind_io]
        apply bind_run got
        apply bind_run read
        dsimp only
        simp only [pure_bind_io]
        exact bind_run reached rfl
      | some input =>
        change readInput cfg.reader before.installed.1 before.lookAhead u = .ok (some input) v at read
        change live remaining v at ready
        obtain ⟨after,t,⟨turn⟩,_,next⟩ := recordTurn host edges startup prior (owned remaining) got h head read ready
        have decreased : inputSize after.remaining after.lookAhead < size := by
          rw [turn.advanced, ← sizeEq]
          exact nextInput.decreases turn.chosen
        have storedNext : CellRead live after.remaining cell after.installed t := by
          have same := (Prod.mk.inj (turn.chosen.symm.trans h)).2
          simpa only [turn.advanced,Cursor.advance,same] using next
        obtain ⟨ret,z,tail,finished⟩ := ih _ decreased (.snoc prior turn) storedNext rfl
        refine ⟨ret,z,?_,finished⟩
        unfold loop at tail ⊢
        simp only [Lean.Loop.forIn] at tail ⊢
        conv_lhs => rw [repeatM.Internal.eq_of_monadTail, repeatM.body]
        conv_lhs => unfold loopBody
        simp only [bind_assoc_io,pure_bind_io]
        have inputWorld := (EST.Out.ok.inj (turn.readInstalled.symm.trans got)).2
        have recordedRead := turn.readInput
        rw [inputWorld] at recordedRead
        obtain ⟨sameInput,sameRead⟩ := EST.Out.ok.inj (recordedRead.symm.trans read)
        have measuredEq := Option.some.inj sameInput
        have turnRan := turn.processed
        rw [measuredEq,sameRead] at turnRan
        apply bind_run got
        apply bind_run read
        dsimp only
        simp only [bind_assoc_io]
        apply bind_run turnRan
        rw [turn.advanced] at tail
        unfold loopBody at tail
        simpa only [Cursor.advance,measuredEq,bind_assoc_io,pure_bind_io] using tail

local macro "close_turn" : tactic =>
  `(tactic| first
    | rfl
    | (dsimp only [assemblyInitial,processTurn,turnReport,observedWorker]
       simp only [bind_assoc_io,pure_bind_io]
       rfl))

/-- Every finite measured input sequence reaches the actual previous return
    before continuing, and the final controller is read at normal EOF. -/
theorem serve_complete {cfg judge live frames initial s}
    (host : Host cfg live) (edges : EdgeDelivery cfg judge live ⟨(initial,none),1,none,frames⟩ s)
    (owned : ∀ (cell : InstallCell) value frames s t,
      (IO.mkRef value : IO InstallCell) s = .ok cell t → (host.refs frames).owns cell)
    (ready : live frames s) :
    At (serve cfg.providers cfg.action id cfg.label cfg.replay cfg.past initial cfg.reader cfg.execution) s
      (fun returned t => live [] t ∧ RecordedSession cfg judge ⟨(initial,none),1,none,frames⟩ s returned t) := by
  obtain ⟨_,u,printed,hu⟩ := host.initialized frames initial s ready
  obtain ⟨cell,v,allocated,hv⟩ := (host.refs frames).alloc ((initial,none) : Retained.Controller × Option Retained.Pending) u hu
  obtain ⟨r,z,ran,done,last,entry,readAt,eofAt,prior,empty,got,eof,final,returned⟩ :=
    loop.run host edges ⟨u,printed,allocated⟩ (fun remaining => owned cell _ remaining u v allocated)
      (before := ⟨(initial,none),1,none,frames⟩) .start (host.opened frames _ u cell v allocated hv)
  refine ⟨r,z,?_,done,⟨cell,last,u,v,entry,eofAt,printed,allocated,prior,empty,readAt,got,eof,final,returned⟩⟩
  unfold serve
  apply bind_run printed
  apply bind_run allocated
  unfold loop at ran
  simp only [ForIn.forIn] at ran ⊢
  convert ran using 2
  congr 1
  funext _ position
  unfold loopBody readInput routeInput
  simp only [bind_assoc_io,pure_bind_io]
  congr 1
  funext value
  cases h : position.2 with
  | none =>
    simp only [h,bind_assoc_io,pure_bind_io]
    congr 1
    funext reading
    obtain ⟨command,width⟩ := reading
    cases command with
    | error why => rfl
    | ok maybe =>
      cases maybe with
      | none => rfl
      | some x =>
        obtain ⟨session,generation,op⟩ := x
        cases op
        case part part => cases part <;> close_turn
        all_goals close_turn
  | some held =>
    obtain ⟨x,width⟩ := held
    simp only [h,bind_assoc_io,pure_bind_io]
    obtain ⟨session,generation,op⟩ := x
    cases op
    case part part => cases part <;> close_turn
    all_goals close_turn

end Zcash.Runtime.NU8AcceptanceSession
