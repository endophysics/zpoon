import Zcash.Validator.Historical
import Zcash.Validator.Historical.Physical
import Zcash.Validator.Historical.FacadeOutput

namespace Zcash.Validator.Historical.Proofs

open Zcash.Runtime Zcash.Runtime.Historical Zcash.Runtime.Historical.BranchProbe
open WorkerReplay WorkerPublication Zcash.Runtime.Report
open Zcash.Chain.Historical Zcash.Chain.Historical.Branch

-- Only this proof adapter needs the implementation names of the legacy
-- non-module facade. The supported theorem layer uses the public operations.
local macro "historical%" n:ident : term =>
  return Lean.mkIdent ((Lean.Name.num `_private.Zcash.Validator.Historical 0) ++
    `Zcash.Validator.Historical ++ n.getId.eraseMacroScopes)

local macro "unfoldHistorical " n:ident : tactic => do
  let id := Lean.mkIdent ((Lean.Name.num `_private.Zcash.Validator.Historical 0) ++
    `Zcash.Validator.Historical ++ n.getId.eraseMacroScopes)
  `(tactic| unfold $id:ident)

local macro "unfoldHistoricalAt " n:ident " at " h:ident : tactic => do
  let id := Lean.mkIdent ((Lean.Name.num `_private.Zcash.Validator.Historical 0) ++
    `Zcash.Validator.Historical ++ n.getId.eraseMacroScopes)
  `(tactic| unfold $id:ident at $h:ident)

abbrev RawLive := historical% Live

abbrev RawLive.mk : Providers → Actor → Nat → Nat → Nat → Option (String → IO Unit) →
    Option Delivered → RawLive := historical% Live.mk
abbrev RawLive.provider : RawLive → Providers := historical% Live.provider
abbrev RawLive.actor : RawLive → Actor := historical% Live.actor
abbrev RawLive.rank : RawLive → Nat := historical% Live.rank
abbrev RawLive.invocation : RawLive → Nat := historical% Live.invocation
abbrev RawLive.nomination : RawLive → Nat := historical% Live.nomination
abbrev RawLive.sink : RawLive → Option (String → IO Unit) := historical% Live.sink
abbrev RawLive.last : RawLive → Option Delivered := historical% Live.last

local notation "handleCell" => (historical% Handle.cell)
local notation "handleKey" => (historical% Handle.key)
local macro "mutexRef" : term => return Lean.mkIdent ((Lean.Name.num `_private.Zcash.Validator.Historical.Physical 0) ++
  `Zcash.Validator.Historical.Proofs.mutexRef)

/-- The selected worker starts after the spool, its own failure marker and
its diagnostic reference have actually been allocated. No file write,
checker return or diagnostic event is a field of this relation. -/
structure Started (s : World) (provider : Providers) (invocation : Nat) (owner : List Nat)
    (command : SelectionProbe.Command) (spool : Report.Attempts) (failed : IO.Ref Bool)
    (context : AttemptContext) (w : World) : Prop where
  allocated : ∃ t u ref, SpoolStart s spool t ∧ IO.mkRef false t = .mk failed u ∧
    IO.mkRef none u = .mk ref w ∧ context = ⟨invocation,owner,some command.name,modeSeries provider,ref⟩

def outputDelivery : Option Bool → Historical.Delivery
  | none => .notRequested
  | some true => .complete
  | some false => .incomplete

def finishActor (actor : Actor) (context : AttemptContext) (step : SelectionProbe.Transition)
    (saved : Bool) (output : Option Bool) : Actor :=
  let installed := selectedInstall actor.controller actor.selection step saved
  let chosen := actor.afterSelection step installed
  let outcome := selectionOutcome context step installed
  match output with
  | none => chosen.installed outcome
  | some complete => chosen.delivered outcome complete

theorem finishActor_coordinates (actor : Actor) (context : AttemptContext)
    (step : SelectionProbe.Transition) (saved : Bool) (output : Option Bool) :
    let installed := selectedInstall actor.controller actor.selection step saved
    (finishActor actor context step saved output).controller = installed.controller ∧
      (finishActor actor context step saved output).selection = installed.selection := by
  cases output <;> simp only [finishActor, Actor.delivered] <;>
    unfold Actor.installed <;> split <;> exact ⟨rfl,rfl⟩

theorem finishActor_keep_incomplete (actor : Actor) (context : AttemptContext)
    (step : SelectionProbe.Transition) (saved : Bool) (output : Option Bool)
    (notTorn : output ≠ some false) :
    (finishActor actor context step saved output).incomplete = actor.incomplete := by
  cases output with
  | none =>
    simp only [finishActor]
    unfold Actor.installed
    split <;> rfl
  | some complete =>
    cases complete
    · exact (notTorn rfl).elim
    · simp only [finishActor,Actor.delivered,↓reduceIte]
      unfold Actor.installed
      split <;> rfl

/-- The selected state and the delivery mark are computed from the same
sealed invocation, including the rollback when the spool did not seal. -/
def finishCommand (live : RawLive) (command : SelectionProbe.Command) (context : AttemptContext)
    (step : SelectionProbe.Transition) (saved : Bool) (output : Option Bool) : RawLive :=
  let installed := selectedInstall live.actor.controller live.actor.selection step saved
  let actor := finishActor live.actor context step saved output
  let rank := if installed.committed then step.rank.getD live.rank else live.rank
  let last : Delivered := ⟨live.invocation, context.operation, actor.controller.generation,
    installed.committed, step.progress, outputDelivery output⟩
  let nomination := match command with | .plan => live.invocation | _ => live.nomination
  RawLive.mk live.provider actor rank (live.invocation + 1) nomination live.sink (some last)

/-- Writes to the unique facade payload. A report is *constructed* by
`finishCommand`; neither a sink, an arbitrary actor/document function nor a
world predicate can be injected by a command. Cut transfer only drops the
saved nomination. -/
inductive CellUpdate (live : RawLive) : RawLive → Prop where
  | keep : CellUpdate live live
  | finish (command context step saved output) :
      CellUpdate live (finishCommand live command context step saved output)
  | transfer (run : SelectionProbe.Session) (selected : live.actor.selection = some run) :
      CellUpdate live (RawLive.mk live.provider
        {live.actor with selection := some {run with saved := none}}
        live.rank live.invocation live.nomination live.sink live.last)

abbrev Memory := Store RawLive CellUpdate

/-- The single initial value that startup must be able to allocate. -/
def ReadyToOpen (memory : Memory) (cfg : Config) (p : Providers) (root : Zcash.Validation.Historical.State)
    (s : World) : Prop :=
  let c : Controller := ⟨⟨root,[]⟩,0⟩
  let actor : Actor := {controller := c, selection := some ⟨Selection.start c cfg.limits,none⟩}
  memory.available s ∧ memory.admits (RawLive.mk p actor 0 1 0 cfg.sink none)

def WriteAt (memory : Memory) (m : Std.BaseMutex) (before after : RawLive) (s : World) : Prop :=
  memory.held m s ∧ CellUpdate before after

abbrev publicSnapshot := historical% deliverySnapshot

/-- The reached side of a sealed command: optional report storage and
delivery, reading back its temporary actor reference, then file cleanup.
No callback may reenter the locked handle; no arbitrary IO termination or
durability assumption is needed. -/
structure FinishHost (memory : Memory) (mutex : Std.BaseMutex) (live : RawLive)
    (context : AttemptContext) (spool : Attempts) (step : SelectionProbe.Transition)
    (saved : Bool) (s : World) (output : Option Bool) : Prop where
  reached : ∃ t,
    (match live.sink, output with
     | none, none => t = s
     | some sink, some complete => ∃ ref u v,
       IO.mkRef live.actor s = .mk ref u ∧
       OutputPrimitives sink publicSnapshot ref live.actor context spool step saved complete u v ∧
       (ref.get : IO Actor) v = .ok (finishActor live.actor context step saved output) t
     | _, _ => False) ∧ SpoolClose memory spool t ∧ memory.held mutex t

theorem finishActor_has_delivery (actor : Actor) (context : AttemptContext)
    (step : SelectionProbe.Transition) (saved complete : Bool) :
    (finishActor actor context step saved (some complete)).last.any (·.complete) = complete := rfl

theorem newHandle_at {memory : Memory} {s} (ready : memory.available s) (live : RawLive)
    (ok : memory.admits live) :
    ∃ h t, (historical% newHandle) live s = .ok h t ∧ memory.cell (handleCell h) (some live) t ∧
      memory.unchanged s t ∧ (∀ other, memory.held other s → (handleCell h).mutex ≠ other) ∧
      ∃ u, IO.mkRef () s = .mk (handleKey h) u := by
  obtain ⟨key,u,keyAt,frame⟩ := memory.allocate ready () .token
  obtain ⟨m,t,make,stored,transfer,fresh⟩ := Store.new_at (memory.available_of frame ready) live ok
  refine ⟨(historical% Handle.mk) key m,t,?_,stored,memory.trans frame transfer,?_,u,keyAt⟩
  · unfoldHistorical newHandle
    simp only [bindIO, EST.bind, lifted keyAt, lifted make, pureIO]
  · exact fun other held => fresh other (memory.held_of frame held)

/-- Lift the genuine selected command through both sides of the mandatory
spool gate and the optional report. The postcondition describes the callback
on the exact actor that will be installed in the public handle's cell. -/
theorem perform_at {memory : Memory} {m : Std.BaseMutex} {live : RawLive} {run s command}
    {answer : RawLive → SelectionProbe.Session → SelectionProbe.Transition → Bool → Historical.Delivery → Except Error α}
    {post : (RawLive × Except Error α) → Prop}
    (ready : memory.available s)
    (session : live.actor.selection = some run) (controller : live.actor.controller = run.book.current)
    (body : ∀ spool failed context t, Started s live.provider live.invocation
        [run.book.current.generation,run.book.revision] command spool failed context t →
      At (TypedSelection.runSealed live.provider context spool failed run command) t (fun sealed u =>
        ∃ output, FinishHost memory m live context spool sealed.1 sealed.2 u output ∧
          ∃ next, (selectedInstall live.actor.controller live.actor.selection sealed.1 sealed.2).selection =
            some next ∧
          post (finishCommand live command context sealed.1 sealed.2 output,
            answer (finishCommand live command context sealed.1 sealed.2 output) next sealed.1 sealed.2
              (outputDelivery output)))) :
    At ((historical% perform) live run command answer) s (fun out t => WriteAt memory m live out.1 t ∧ post out) := by
  unfoldHistorical perform
  apply withAttempts_at ready
  intro spool t started _ available
  obtain ⟨failed,u,failedAt,first⟩ := memory.allocate available false .failed
  obtain ⟨diag,v,diagAt,_⟩ := memory.allocate (memory.available_of first available) (none : Option Report.Document) .diagnostic
  let ctx : AttemptContext := ⟨live.invocation,[run.book.current.generation,run.book.revision],some command.name,
    modeSeries live.provider,diag⟩
  obtain ⟨⟨step,saved⟩,w,ran,output,service,next,selected,ret⟩ :=
    body spool failed ctx v ⟨t,u,diag,started,failedAt,diagAt,rfl⟩
  obtain ⟨z,report,cleanup,held⟩ := service.reached
  let after := finishCommand live command ctx step saved output
  refine ⟨(after, answer after next step saved (outputDelivery output)),z,?_,cleanup,
    fun _ frame => ⟨⟨memory.held_of frame held,.finish command ctx step saved output⟩,ret⟩⟩
  have nextAt : (finishActor live.actor ctx step saved output).selection = some next :=
    (finishActor_coordinates live.actor ctx step saved output).2.trans selected
  suffices presented :
      (historical% deliverSelection) live ctx spool step saved
        (selectedInstall live.actor.controller live.actor.selection step saved) w =
        .ok (finishActor live.actor ctx step saved output,outputDelivery output) z by
    simp only [controller, bindIO, EST.bind, lifted failedAt, lifted diagAt]
    rw [show (TypedSelection.runSealed live.provider ctx spool failed run command) v = _ from ran]
    simp only [controller,RawLive.actor,RawLive.provider,RawLive.invocation,ctx] at presented
    simp only [presented]
    simp only [RawLive.actor,RawLive.provider,RawLive.invocation,ctx] at nextAt
    simp only [nextAt,pureIO,after,finishCommand,controller]
    rfl
  unfoldHistorical deliverSelection
  change (match live.sink with
    | none => (pure (finishActor live.actor ctx step saved none, Outcome.Delivery.notRequested) :
        IO (Actor × Historical.Delivery))
    | some sink => do
      let ref ← IO.mkRef live.actor
      presentSelected sink publicSnapshot ref live.actor ctx spool 0 false (step,saved)
      let chosen : Actor ← ref.get
      pure (chosen, if chosen.last.any BranchProbe.Delivery.complete then .complete else .incomplete)) w =
    .ok (finishActor live.actor ctx step saved output,outputDelivery output) z
  cases mode : live.sink <;> cases output
  · obtain rfl : z = w := by simpa only [mode] using report
    rfl
  · simp [mode] at report
  · simp [mode] at report
  · rename_i sink complete
    have ops : ∃ ref a b, IO.mkRef live.actor w = .mk ref a ∧
        OutputPrimitives sink publicSnapshot ref live.actor ctx spool step saved complete a b ∧
        (ref.get : IO Actor) b = .ok (finishActor live.actor ctx step saved (some complete)) z := by
      simpa only [mode] using report
    obtain ⟨ref,a,b,alloc,send,read⟩ := ops
    simp only [bindIO, EST.bind, lifted alloc, send.ran, read, finishActor_has_delivery, pureIO]
    cases complete <;> rfl

/-- The spool for a command can be requested only after this entry world's
lock/read, optionally followed by the actual ownership comparison. `held`
alone would require the same storage service at unrelated later starts. -/
structure CommandLock (memory : Memory) (h : Handle) (entry s : World) : Prop where
  held : memory.held (handleCell h).mutex s
  reached : ∃ t u live, (handleCell h).mutex.lock entry = .mk () t ∧
    ((mutexRef (handleCell h)).get : BaseIO (Option RawLive)) t = .mk (some live) u ∧
    (s = u ∨ (handleKey h).ptrEq (m := BaseIO) (handleKey h) u = .mk true s)

/-- The exact prefix before a public command inspects its owner key. -/
structure ReadLock (memory : Memory) (h : Handle) (entry s : World) : Prop where
  held : memory.held (handleCell h).mutex s
  reached : ∃ t live, (handleCell h).mutex.lock entry = .mk () t ∧
    ((mutexRef (handleCell h)).get : BaseIO (Option RawLive)) t = .mk (some live) s

theorem ReadLock.direct {memory h entry s} (start : ReadLock memory h entry s) : CommandLock memory h entry s := by
  obtain ⟨t,live,lock,read⟩ := start.reached
  exact ⟨start.held,t,s,live,lock,read,.inl rfl⟩

theorem ReadLock.compared {memory h entry s u} (start : ReadLock memory h entry s)
    (same : (handleKey h).ptrEq (m := BaseIO) (handleKey h) s = .mk true u)
    (frame : memory.unchanged s u) : CommandLock memory h entry u := by
  obtain ⟨t,live,lock,read⟩ := start.reached
  exact ⟨memory.held_of frame start.held,t,s,live,lock,read,.inr same⟩

theorem withLive_entry {memory : Memory} {h : Handle} {live : RawLive} {run s}
    {action : RawLive → SelectionProbe.Session → IO (RawLive × Except Error α)}
    {post : Except Error α → RawLive → World → Prop}
    (current : memory.cell (handleCell h) (some live) s) (session : live.actor.selection = some run)
    (body : ∀ u, ReadLock memory h s u → memory.available u →
      At (action live run) u (fun out v => WriteAt memory (handleCell h).mutex live out.1 v ∧
        ∀ w, memory.cell (handleCell h) (some out.1) w → memory.available w → post out.2 out.1 w)) :
    At ((historical% withLive) h action) s (fun out t => ∃ next,
      memory.cell (handleCell h) (some next) t ∧ post out next t) := by
  -- The closed arms exit before the write; use the actual proven read of
  -- `some live` to specialize the state-ref action before comparing it.
  obtain ⟨t,u,lock,read,owns,ready⟩ := memory.enter current
  obtain ⟨⟨after,out⟩,v,ran,held,done⟩ := body u ⟨owns,t,live,lock,read⟩ ready
  obtain ⟨w,z,write,unlock,stored,available,_⟩ := memory.leave current held.1 (some after)
    (fun _ eq => Option.some.inj eq ▸ memory.advance (memory.admitted current) held.2)
  refine ⟨out,z,?_,after,stored,done z stored available⟩
  unfoldHistorical withLive
  rw [mutexAtomic]
  apply finallyIO _ (lifted unlock)
  have readIO : ((mutexRef (handleCell h)).get : IO (Option RawLive)) t = .ok (some live) u := lifted read
  have writeIO : ((mutexRef (handleCell h)).set (some after) : IO Unit) v = .ok () w := lifted write
  change ((liftM (handleCell h).mutex.lock : IO Unit) >>= _) s = _
  simp only [bindIO, EST.bind, lifted lock, atomicBind, atomicGet, readIO, session, atomicLift, ran,
    atomicSet, writeIO, atomicPure, pureIO]

theorem withLive_at {memory : Memory} {h : Handle} {live : RawLive} {run s}
    {action : RawLive → SelectionProbe.Session → IO (RawLive × Except Error α)}
    {post : Except Error α → RawLive → World → Prop}
    (current : memory.cell (handleCell h) (some live) s) (session : live.actor.selection = some run)
    (body : ∀ u, memory.held (handleCell h).mutex u → memory.available u →
      At (action live run) u (fun out v => WriteAt memory (handleCell h).mutex live out.1 v ∧
        ∀ w, memory.cell (handleCell h) (some out.1) w → memory.available w → post out.2 out.1 w)) :
    At ((historical% withLive) h action) s (fun out t => ∃ next,
      memory.cell (handleCell h) (some next) t ∧ post out next t) :=
  withLive_entry current session fun u start => body u start.held

/-- Run any live operation in a scoped store, exposing the same framed
cells at the body boundary and at the actual public return. -/
theorem withLive_framed_at {memory : Memory} {laws : memory.FrameLaws} {cells h live run s}
    {action : RawLive → SelectionProbe.Session → IO (RawLive × Except Error α)}
    {post : Except Error α → RawLive → World → Prop}
    (current : memory.cell (handleCell h) (some live) s) (session : live.actor.selection = some run)
    (framed : memory.Spent cells s)
    (body : ∀ u, (memory.withFrame laws cells).held (handleCell h).mutex u →
      (memory.withFrame laws cells).available u →
      At (action live run) u (fun out v => WriteAt (memory.withFrame laws cells) (handleCell h).mutex live out.1 v ∧
        ∀ w, (memory.withFrame laws cells).cell (handleCell h) (some out.1) w →
          (memory.withFrame laws cells).available w → post out.2 out.1 w)) :
    At ((historical% withLive) h action) s (fun out t => ∃ next,
      memory.cell (handleCell h) (some next) t ∧ memory.Spent cells t ∧ post out next t) :=
  (withLive_at (Store.scoped_live current framed) session body).weaken
    fun _ _ ⟨next, stored, result⟩ => ⟨next, stored.1, stored.2.1, result⟩

/-- The actual final write and unlock, from the action's return world to
the world returned by the public call. -/
def ReleasedAt (h : Handle) (after : RawLive) (s t : World) : Prop :=
  ∃ w, ((mutexRef (handleCell h)).set (some after) : IO Unit) s = .ok () w ∧
    (liftM (handleCell h).mutex.unlock : IO Unit) w = .ok () t

theorem withLive_released_readback {memory : Memory} {h : Handle} {live : RawLive} {run s t}
    {action : RawLive → SelectionProbe.Session → IO (RawLive × Except Error α)}
    {out : Except Error α}
    (current : memory.cell (handleCell h) (some live) s) (session : live.actor.selection = some run)
    (ran : ((historical% withLive) h action) s = .ok out t) :
    ∃ u v after, ReadLock memory h s u ∧ memory.available u ∧
      action live run u = .ok (after,out) v ∧ ReleasedAt h after v t := by
  obtain ⟨r,u,lock,read,owns,ready⟩ := memory.enter current
  unfoldHistoricalAt withLive at ran
  rw [mutexAtomic] at ran
  obtain ⟨v,_,entered,released⟩ := finallyIO_trace ran
  have readIO : ((mutexRef (handleCell h)).get : IO (Option RawLive)) r = .ok (some live) u := lifted read
  change ((liftM (handleCell h).mutex.lock : IO Unit) >>= _) s = _ at entered
  simp only [bindIO,EST.bind,lifted lock,atomicBind,atomicGet,readIO,session,atomicLift] at entered
  let keep := fun (pair : RawLive × Except Error α) => do
    let (after,answer) := pair
    ((mutexRef (handleCell h)).set (some after) : IO Unit)
    pure answer
  have body : (action live run >>= keep) u = .ok out v := by
    simpa only [keep,bindIO,EST.bind,atomicSet,atomicPure] using entered
  obtain ⟨⟨after,answer⟩,w,acted,stored⟩ := returned_bind body
  obtain ⟨⟨⟩,z,written,done⟩ := returned_bind (show (((mutexRef (handleCell h)).set (some after) : IO Unit) >>=
    fun _ => (pure answer : IO (Except Error α))) w = .ok out v from stored)
  obtain ⟨rfl,rfl⟩ := EST.Out.ok.inj (show EST.Out.ok answer z = EST.Out.ok out v from done)
  exact ⟨u,w,after,⟨owns,r,live,lock,read⟩,ready,acted,z,written,released⟩

/-- Read the exact action return and its entry world through the public mutex. -/
theorem withLive_readback {memory : Memory} {h : Handle} {live : RawLive} {run s t}
    {action : RawLive → SelectionProbe.Session → IO (RawLive × Except Error α)}
    {out : Except Error α}
    (current : memory.cell (handleCell h) (some live) s) (session : live.actor.selection = some run)
    (ran : ((historical% withLive) h action) s = .ok out t) :
    ∃ u v after, ReadLock memory h s u ∧ memory.available u ∧
      action live run u = .ok (after,out) v := by
  obtain ⟨u,v,after,held,ready,body,_⟩ := withLive_released_readback current session ran
  exact ⟨u,v,after,held,ready,body⟩

/-- The prefix of a selection call, from its entry world through the lock
and the read of this admitted payload, and (where applicable) the actual
owner comparison. `s` is the world where the command starts its spool. -/
structure SelectionCallEntry (memory : Memory) (h : Handle) (entry : World)
    (owner : Option (IO.Ref Unit)) (live : RawLive) (s : World) : Prop where
  current : memory.cell (handleCell h) (some live) entry
  reached : ∃ t u, (handleCell h).mutex.lock entry = .mk () t ∧
    ((mutexRef (handleCell h)).get : BaseIO (Option RawLive)) t = .mk (some live) u ∧
    match owner with
    | none => s = u
    | some key => (handleKey h).ptrEq (m := BaseIO) key u = .mk true s

theorem ReadLock.read_at {memory h entry live s}
    (start : ReadLock memory h entry s)
    (current : memory.cell (handleCell h) (some live) entry) :
    ∃ t, (handleCell h).mutex.lock entry = .mk () t ∧
      ((mutexRef (handleCell h)).get : BaseIO (Option RawLive)) t = .mk (some live) s := by
  obtain ⟨t,u,locked,read,_,_⟩ := memory.enter current
  obtain ⟨v,_,locked',read'⟩ := start.reached
  obtain rfl : t = v := (ST.Out.mk.inj (locked.symm.trans locked')).2
  obtain ⟨_,rfl⟩ := ST.Out.mk.inj (read.symm.trans read')
  exact ⟨_,locked,read⟩

theorem SelectionCallEntry.direct {memory h entry live s}
    (current : memory.cell (handleCell h) (some live) entry)
    (start : ReadLock memory h entry s) :
    SelectionCallEntry memory h entry none live s := by
  obtain ⟨t,locked,read⟩ := start.read_at current
  exact ⟨current,t,s,locked,read,rfl⟩

theorem SelectionCallEntry.compared {memory h entry key live s w}
    (current : memory.cell (handleCell h) (some live) entry)
    (start : ReadLock memory h entry s)
    (compared : (handleKey h).ptrEq (m := BaseIO) key s = .mk true w) :
    SelectionCallEntry memory h entry (some key) live w := by
  obtain ⟨t,locked,read⟩ := start.read_at current
  exact ⟨current,t,s,locked,read,compared⟩

theorem SelectionCallEntry.payload_eq {memory h entry owner live payload s}
    (reached : SelectionCallEntry memory h entry owner live s)
    (current : memory.cell (handleCell h) (some payload) entry) : live = payload := by
  obtain ⟨t,_,locked,read,_,_⟩ := memory.enter current
  obtain ⟨v,_,locked',read',_⟩ := reached.reached
  obtain rfl : t = v := (ST.Out.mk.inj (locked.symm.trans locked')).2
  exact Option.some.inj (ST.Out.mk.inj (read'.symm.trans read)).1

private def reportBeforeActorWrite (sink : String → IO Unit) (ref : IO.Ref Actor)
    (actor : Actor) (outcome : Report.Outcome) (attempts diagnostics : Document)
    (body : IO (List (String × Document))) : IO Bool :=
  installAndReport ref (actor.installed outcome) fun chosen => do
    try
      discard <| emit sink outcome 0
        (reportDocument outcome chosen.controller.generation (actor.publication outcome)
          attempts diagnostics body)
      pure true
    catch _ =>
      WorkerServed.outputFailureNotice sink outcome
      pure false

/-- An actual selection presentation up to and including its terminal actor
write, before the facade reads the temporary reference. The same execution
fixes the decision, the report completion bit and the written actor. It need
not commit, complete delivery, or return any callback result. -/
structure SelectionActorWriteReached (live : RawLive) (run : SelectionProbe.Session)
    (command : SelectionProbe.Command) (sink : String → IO Unit) (s : World)
    (ref : IO.Ref Actor) (written : World) (expected : Actor) : Prop where
  sink_eq : live.sink = some sink
  session : live.actor.selection = some run
  reached : ∃ spool failed context prep step saved sealed allocated attempts diagnostics frozen complete before,
    Started s live.provider live.invocation [run.book.current.generation,run.book.revision]
      command spool failed context prep ∧
    TypedSelection.runSealed live.provider context spool failed run command prep = .ok (step,saved) sealed ∧
    IO.mkRef live.actor sealed = .mk ref allocated ∧
    spool.snapshot allocated = .ok (attempts,diagnostics) frozen ∧
    (let installed := selectedInstall live.actor.controller live.actor.selection step saved
     let actor := live.actor.afterSelection step installed
     reportBeforeActorWrite sink ref actor (selectionOutcome context step installed) attempts diagnostics
       (selectedBody publicSnapshot actor context false step saved) frozen = .ok complete before) ∧
    expected = finishActor live.actor context step saved (some complete) ∧
    (ref.set expected : IO Unit) before = .ok () written

/-- Only the read immediately after a reached terminal write for this
command. In particular this is not a law for all `IO.Ref Actor` writes. -/
def ReachedActorReadback (memory : Memory) (h : Handle) (entry : World)
    (owner : Option (IO.Ref Unit)) (live : RawLive) (run : SelectionProbe.Session)
    (command : SelectionProbe.Command) : Prop :=
  ∀ ⦃s sink ref written expected read done⦄,
    SelectionCallEntry memory h entry owner live s →
    SelectionActorWriteReached live run command sink s ref written expected →
    (ref.get : IO Actor) written = .ok read done → read = expected

private theorem deliverSelection_readback {live : RawLive} {run command context spool failed prep step saved s t actor delivery}
    {start : World} (session : live.actor.selection = some run)
    (started : Started start live.provider live.invocation [run.book.current.generation,run.book.revision]
      command spool failed context prep)
    (sealed : TypedSelection.runSealed live.provider context spool failed run command prep = .ok (step,saved) s)
    (reads : ∀ ⦃sink ref written expected read done⦄,
      SelectionActorWriteReached live run command sink start ref written expected →
      (ref.get : IO Actor) written = .ok read done → read = expected)
    (ran : (historical% deliverSelection) live context spool step saved
      (selectedInstall live.actor.controller live.actor.selection step saved) s = .ok (actor,delivery) t) :
    ∃ output, actor = finishActor live.actor context step saved output ∧ delivery = outputDelivery output := by
  unfoldHistoricalAt deliverSelection at ran
  cases mode : live.sink with
  | none =>
    simp only [RawLive.sink] at mode
    rw [mode] at ran
    have pair := Prod.mk.inj (EST.Out.ok.inj ran).1
    exact ⟨none,pair.1.symm,pair.2.symm⟩
  | some sink =>
    simp only [RawLive.sink] at mode
    rw [mode] at ran
    obtain ⟨ref,allocated,alloc,body⟩ := returned_bind ran
    obtain ⟨⟨⟩,written,presented,rest⟩ := returned_bind body
    obtain ⟨chosen,_,read,returned⟩ := returned_bind rest
    unfold presentSelected at presented
    obtain ⟨⟨attempts,diagnostics⟩,frozen,snapshot,shown⟩ := returned_bind presented
    let installed := selectedInstall live.actor.controller live.actor.selection step saved
    let updated := live.actor.afterSelection step installed
    change (reportBeforeActorWrite sink ref updated (selectionOutcome context step installed) attempts diagnostics
      (selectedBody publicSnapshot updated context false step saved) >>= fun complete =>
      (ref.set (finishActor live.actor context step saved (some complete)) : IO Unit)) frozen =
        .ok () written at shown
    obtain ⟨complete,before,reported,terminal⟩ := returned_bind shown
    have allocatedAt : IO.mkRef live.actor s = .mk ref allocated := by
      cases actual : IO.mkRef live.actor s with
      | mk fresh u =>
        obtain ⟨rfl,rfl⟩ := EST.Out.ok.inj ((lifted actual).symm.trans alloc)
        rfl
    have chosenEq : chosen = finishActor live.actor context step saved (some complete) :=
      reads ⟨mode,session,spool,failed,context,prep,step,saved,s,allocated,attempts,diagnostics,frozen,
        complete,before,started,sealed,allocatedAt,snapshot,reported,rfl,terminal⟩ read
    have pair := Prod.mk.inj (EST.Out.ok.inj returned).1
    refine ⟨some complete,pair.1.symm.trans chosenEq,pair.2.symm.trans ?_⟩
    rw [chosenEq, finishActor_has_delivery]
    cases complete <;> rfl

private theorem perform_callback_readback {memory : Memory} {live : RawLive} {run s t command after out}
    {answer : RawLive → SelectionProbe.Session → SelectionProbe.Transition → Bool → Historical.Delivery → Except Error α}
    (ready : memory.available s) (controller : live.actor.controller = run.book.current)
    (ran : ((historical% perform) live run command answer) s = .ok (after,.ok out) t) :
    ∃ spool failed context step saved chosen delivery actor entry sealed done,
      context.invocation = live.invocation ∧ context.operation = some command.name ∧
      Started s live.provider live.invocation [run.book.current.generation,run.book.revision]
        command spool failed context entry ∧
      TypedSelection.runSealed live.provider context spool failed run command entry = .ok (step,saved) sealed ∧
      (historical% deliverSelection) live context spool step saved
        (selectedInstall live.actor.controller live.actor.selection step saved) sealed = .ok (actor,delivery) done ∧
      actor.selection = some chosen ∧
      after = RawLive.mk live.provider actor
        (if (selectedInstall live.actor.controller live.actor.selection step saved).committed
          then step.rank.getD live.rank else live.rank) (live.invocation + 1)
        (match command with | .plan => live.invocation | _ => live.nomination) live.sink
        (some ⟨live.invocation,context.operation,actor.controller.generation,saved && step.committed,
          step.progress,delivery⟩) ∧
      answer after chosen step saved delivery = .ok out := by
  unfoldHistoricalAt perform at ran
  obtain ⟨spool,u,v,spoolStart,available,body⟩ := withAttempts_readback ready ran
  obtain ⟨failed,w,failedAt,first⟩ := memory.allocate available false .failed
  obtain ⟨diag,z,diagAt,_⟩ := memory.allocate (memory.available_of first available) (none : Option Document) .diagnostic
  let ctx : AttemptContext := ⟨live.invocation,[run.book.current.generation,run.book.revision],some command.name,
    modeSeries live.provider,diag⟩
  simp only [controller,bindIO,EST.bind,lifted failedAt,lifted diagAt] at body
  change (TypedSelection.runSealed live.provider ctx spool failed run command >>= _) z = _ at body
  obtain ⟨⟨step,saved⟩,w,chosen,delivered⟩ := returned_bind body
  change ((historical% deliverSelection) live ctx spool step saved
    (selectedInstall run.book.current live.actor.selection step saved) >>= _) w = _ at delivered
  obtain ⟨⟨actor,delivery⟩,done,presented,callback⟩ := returned_bind delivered
  cases selected : actor.selection with
  | none => simp only [selected,pureIO] at callback
            cases (Prod.mk.inj (EST.Out.ok.inj callback).1).2
  | some run' =>
    simp only [selected,pureIO] at callback
    obtain ⟨same,result⟩ := Prod.mk.inj (EST.Out.ok.inj callback).1
    refine ⟨spool,failed,ctx,step,saved,run',delivery,actor,z,w,done,rfl,rfl,
      ⟨u,_,diag,spoolStart,failedAt,diagAt,rfl⟩,chosen,
      (controller ▸ presented),selected,?_,same ▸ result⟩
    rw [← controller] at same
    cases command <;> exact same.symm

/-- A successful public callback witnesses the actual sealed selection.
There is no assumption about arbitrary report success in this direction. -/
theorem perform_success_readback {memory : Memory} {live : RawLive} {run s t command after out}
    {answer : RawLive → SelectionProbe.Session → SelectionProbe.Transition → Bool → Historical.Delivery → Except Error α}
    (ready : memory.available s) (controller : live.actor.controller = run.book.current)
    (ran : ((historical% perform) live run command answer) s = .ok (after,.ok out) t) :
    ∃ spool failed context step saved chosen delivery,
      Returned (TypedSelection.runSealed live.provider context spool failed run command) (step,saved) ∧
      answer after chosen step saved delivery = .ok out := by
  obtain ⟨spool,failed,ctx,step,saved,chosen,delivery,_,entry,sealed,_,_,_,_,raw,_,_,_,callback⟩ :=
    perform_callback_readback ready controller ran
  exact ⟨spool,failed,ctx,step,saved,chosen,delivery,⟨entry,sealed,raw⟩,callback⟩

/-- Bind the returned value and actor to the same actual sealed decision.
The only extra host premise is readback of the reached terminal write
of this invocation, including when the report did not finish delivery. -/
theorem perform_finished_readback {memory : Memory} {h : Handle} {live : RawLive}
    {entryWorld owner run s t command after out}
    {answer : RawLive → SelectionProbe.Session → SelectionProbe.Transition → Bool → Historical.Delivery → Except Error α}
    (ready : memory.available s) (controller : live.actor.controller = run.book.current)
    (session : live.actor.selection = some run)
    (entry : SelectionCallEntry memory h entryWorld owner live s)
    (reads : ReachedActorReadback memory h entryWorld owner live run command)
    (ran : ((historical% perform) live run command answer) s = .ok (after,.ok out) t) :
    ∃ spool failed context step saved chosen output entry sealed,
      context.invocation = live.invocation ∧ context.operation = some command.name ∧
      TypedSelection.runSealed live.provider context spool failed run command entry = .ok (step,saved) sealed ∧
      (selectedInstall live.actor.controller live.actor.selection step saved).selection = some chosen ∧
      after = finishCommand live command context step saved output ∧
      answer after chosen step saved (outputDelivery output) = .ok out := by
  obtain ⟨spool,failed,ctx,step,saved,chosen,delivery,actor,prep,sealed,done,inv,op,started,raw,
    presented,selected,afterEq,callback⟩ := perform_callback_readback ready controller ran
  obtain ⟨output,rfl,rfl⟩ := deliverSelection_readback session started raw
    (fun _ _ _ _ _ _ reached read => reads entry reached read) presented
  have selection := (finishActor_coordinates live.actor ctx step saved output).2.symm.trans selected
  refine ⟨spool,failed,ctx,step,saved,chosen,output,prep,sealed,inv,op,raw,selection,?_,callback⟩
  cases command <;> exact afterEq

end Zcash.Validator.Historical.Proofs
