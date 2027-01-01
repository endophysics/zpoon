import Zcash.Validator.Historical
import Zcash.Validator.Historical.Physical
import Zcash.Runtime.Historical.WorkerPublicationProofs

namespace Zcash.Validator.Historical.Proofs

open Zcash.Runtime Zcash.Runtime.Historical Zcash.Runtime.Historical.BranchProbe
open WorkerReplay WorkerPublication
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

-- Neither byte delivery nor reconstruction of the actor occurs here; this is
-- the pure post-seal projection of `perform`'s no-sink arm.
def finishCommand (live : RawLive) (command : SelectionProbe.Command) (context : AttemptContext)
    (step : SelectionProbe.Transition) : RawLive :=
  let installed := selectedInstall live.actor.controller live.actor.selection step true
  let actor := (live.actor.afterSelection step installed).installed (selectionOutcome context step installed)
  let rank := if installed.committed then step.rank.getD live.rank else live.rank
  let last : Delivered := ⟨live.invocation, context.operation, actor.controller.generation,
    installed.committed, step.progress, .notRequested⟩
  let nomination := match command with | .plan => live.invocation | _ => live.nomination
  RawLive.mk live.provider actor rank (live.invocation + 1) nomination live.sink (some last)

theorem newHandle_at {memory : Memory} {s} (ready : memory.available s) (live : RawLive) :
    ∃ h t, (historical% newHandle) live s = .ok h t ∧ memory.cell (handleCell h) (some live) t ∧
      memory.unchanged s t ∧ ∀ other, memory.held other s → (handleCell h).mutex ≠ other := by
  obtain ⟨key,u,keyAt,frame⟩ := memory.allocate ready ()
  obtain ⟨m,t,make,stored,transfer,fresh⟩ := Memory.new_at (memory.available_of frame ready) (some live)
  refine ⟨(historical% Handle.mk) key m,t,?_,stored,memory.trans frame transfer,?_⟩
  · unfoldHistorical newHandle
    simp only [bindIO, EST.bind, lifted keyAt, lifted make, pureIO]
  · exact fun other held => fresh other (memory.held_of frame held)

/-- Lift the chosen selected-command result through the real optional-spool
lifetime and the exact callback of `perform`. The only wraparound host
requirements at the reached seal are cleanup and continued lock ownership. -/
theorem perform_at {memory : Memory} {m : Std.BaseMutex} {live : RawLive} {run s command}
    {answer : RawLive → SelectionProbe.Session → SelectionProbe.Transition → Bool → Delivery → Except Error α}
    {post : (RawLive × Except Error α) → Prop}
    (ready : memory.available s) (owned : memory.held m s)
    (session : live.actor.selection = some run) (controller : live.actor.controller = run.book.current)
    (quiet : live.sink = none)
    (body : ∀ spool failed context t, Started s live.provider live.invocation
        [run.book.current.generation,run.book.revision] command spool failed context t →
      At (TypedSelection.runSealed live.provider context spool failed run command) t (fun sealed u =>
        sealed.2 = true ∧ SpoolClose memory spool u ∧ memory.held m u ∧
        ∃ next, sealed.1.next = some next ∧
          post (finishCommand live command context sealed.1,
            answer (finishCommand live command context sealed.1) next sealed.1 true .notRequested))) :
    At ((historical% perform) live run command answer) s (fun out t => memory.held m t ∧ post out) := by
  unfoldHistorical perform
  apply withAttempts_at ready
  intro spool t started frame available
  obtain ⟨failed,u,failedAt,first⟩ := memory.allocate available false
  obtain ⟨diag,v,diagAt,_⟩ := memory.allocate (memory.available_of first available) (none : Option Report.Document)
  let ctx : AttemptContext := ⟨live.invocation,[run.book.current.generation,run.book.revision],some command.name,
    modeSeries live.provider,diag⟩
  obtain ⟨⟨step,saved⟩,w,ran,savedAt,cleanup,held,next,stepNext,ret⟩ :=
    body spool failed ctx v ⟨t,u,diag,started,failedAt,diagAt,rfl⟩
  change saved = true at savedAt
  subst saved
  refine ⟨(finishCommand live command ctx step, answer (finishCommand live command ctx step) next step true .notRequested),
    w,?_,cleanup,fun z frame => ⟨memory.held_of frame held,ret⟩⟩
  have after : (finishCommand live command ctx step).actor.selection = some next := by
    change ((live.actor.afterSelection step (selectedInstall live.actor.controller live.actor.selection step true)).installed _).selection = _
    have nextAt : step.next = some next := stepNext
    unfold Actor.installed
    split <;> simp [Actor.afterSelection, selectedInstall, nextAt]
  dsimp only [Prod.fst] at ret
  simp only [controller, bindIO, EST.bind, lifted failedAt, lifted diagAt]
  rw [show (TypedSelection.runSealed live.provider ctx spool failed run command) v = _ from ran]
  simp only [quiet, bindIO, EST.bind, pureIO]
  simp only [finishCommand, RawLive.actor, RawLive.mk, controller, ctx] at after
  rw [after]
  simp only [pureIO, finishCommand, RawLive.mk, controller, ctx, quiet]
  rfl

theorem withLive_at {memory : Memory} {h : Handle} {live : RawLive} {run s}
    {action : RawLive → SelectionProbe.Session → IO (RawLive × Except Error α)}
    {post : Except Error α → RawLive → World → Prop}
    (current : memory.cell (handleCell h) (some live) s) (session : live.actor.selection = some run)
    (body : ∀ u, memory.held (handleCell h).mutex u → memory.available u →
      At (action live run) u (fun out v => memory.held (handleCell h).mutex v ∧
        ∀ w, memory.cell (handleCell h) (some out.1) w → memory.available w → post out.2 out.1 w)) :
    At ((historical% withLive) h action) s (fun out t => ∃ next,
      memory.cell (handleCell h) (some next) t ∧ post out next t) := by
  -- The closed arms exit before the write; use the actual proven read of
  -- `some live` to specialize the state-ref action before comparing it.
  obtain ⟨t,u,lock,read,owns,ready⟩ := memory.enter current
  obtain ⟨⟨after,out⟩,v,ran,held,done⟩ := body u owns ready
  obtain ⟨w,z,write,unlock,stored,available,_⟩ := memory.leave (m := handleCell h) held (some after)
  refine ⟨out,z,?_,after,stored,done z stored available⟩
  unfoldHistorical withLive
  rw [mutexAtomic]
  apply finallyIO _ (lifted unlock)
  have readIO : ((mutexRef (handleCell h)).get : IO (Option RawLive)) t = .ok (some live) u := lifted read
  have writeIO : ((mutexRef (handleCell h)).set (some after) : IO Unit) v = .ok () w := lifted write
  change ((liftM (handleCell h).mutex.lock : IO Unit) >>= _) s = _
  simp only [bindIO, EST.bind, lifted lock, atomicBind, atomicGet, readIO, session, atomicLift, ran,
    atomicSet, writeIO, atomicPure, pureIO]

end Zcash.Validator.Historical.Proofs
