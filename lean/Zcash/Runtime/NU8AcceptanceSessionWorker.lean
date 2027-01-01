module

public import Zcash.Runtime.NU8AcceptanceSession
import all Zcash.Runtime.NU8Acceptance
import all Zcash.Runtime.NU8AcceptanceReturn
import all Init.System.IO
import all Init.System.ST

@[expose] public section

namespace Zcash.Runtime.NU8AcceptanceSession

open Lean Zcash.Experimental.NU8 Acceptance NU8Acceptance
open Zcash.Runtime.Historical NU8Prefix
open Zcash.Runtime.NU8Capacity
open Zcash.Runtime.NU8Capacity.Selection (WorkerOpening)
open Zcash.Runtime.NU8Capacity.AcceptanceWorker (InstallCell RuntimeOpened)
open Zcash.Runtime.NU8AttemptCapacity (closeRefused)

/-- The drawing of a session identifier, the selected batch object, provider
    setup, and the reader all come from the production `runWorker` call. -/
def runtimeContext (options : WorkerOptions) (setup : ReplaySetup) (replay : Replay)
    (providers : Providers) (reader : Frames.Reader) : Context :=
  let past := replay.controller.active
  let co := past.state.profile.consensus
  let label := if co.subsidy.fundingStreams.any (Economics.redirected co (past.state.height + 1))
    then "funded-history" else "historical"
  ⟨providers,options.authorization.action,label,replay,past,reader,setup.providers.execution⟩

structure OpeningEffects {options startup profileBytes genesis live}
    (opening : WorkerOpening options startup profileBytes genesis none live)
    (paths : WorkerPaths) (headerCommand : Array String) (deadline : Nat)
    (limits : NU8MixedShieldedWire.Limits) (oldLimit : Nat) where
  stop : ∀ setup, opening.Established setup → ∀ t, live t →
    At (stopReplay setup.providers none) t (fun _ u => live u)
  entropy : ∀ t, live t → At (IO.getRandomBytes 8) t (fun _ u => live u)
  batch : ∀ session t, live t →
    At (options.spendBatch.mapM (NU8BatchOwner.create session)) t (fun _ u => live u)
  providers : ∀ setup, opening.Established setup → ∀ batch t, live t →
    At (setupProviders options paths setup.providers.localSapling none batch headerCommand deadline limits oldLimit)
      t (fun _ u => live u)
  reader : ∀ t, live t →
    At (do Frames.Reader.ofStream (← IO.getStdin) (options.frameBytes - 1)) t (fun _ u => live u)

private theorem finally_preserves {act : IO α} {cleanup : IO Unit} {s : World}
    {p q : α → World → Prop}
    (ran : At act s p) (dispose : ∀ a t, p a t → At cleanup t (fun _ z => q a z)) :
    At (tryFinally act cleanup) s q := by
  obtain ⟨a,t,ran,valid⟩ := ran
  obtain ⟨_,u,removed,kept⟩ := dispose a t valid
  refine ⟨a,u,?_,kept⟩
  change EST.bind (instMonadFinallyEIO._aux_1 act (fun _ => cleanup)) _ s = _
  simp only [EST.bind,instMonadFinallyEIO._aux_1,ran,removed]
  rfl

private theorem bind_assoc_io (x : IO α) (next : α → IO β) (last : β → IO γ) :
    ((x >>= next) >>= last) = (x >>= fun a => next a >>= last) := by
  funext s
  change EST.bind (EST.bind x next) last s = EST.bind x (fun a => EST.bind (next a) last) s
  cases h : x s <;> simp only [EST.bind,h]

private theorem pure_bind_io (a : α) (f : α → IO β) : (pure a >>= f : IO β) = f a := rfl

def firstCursor (cfg : Context) (session : Nat) (frames : List Frame) : Cursor :=
  ⟨(Retained.Controller.start session cfg.past.state,none),1,none,frames⟩

/-- Runtime startup and EOF of the real worker, indexed by the same locally
    replayed historical parent and the session actually created by this call. -/
structure WorkerSession {options startup profileBytes genesis live}
    (opening : WorkerOpening options startup profileBytes genesis none live) (m : Meaning) (lines : Nat → String)
    (paths : WorkerPaths) (headerCommand : Array String) (deadline : Nat)
    (limits : NU8MixedShieldedWire.Limits) (oldLimit : Nat) (frames : List Frame) (judge : Context → Judgment)
    (returned : Retained.Controller) (t : World) : Prop where
  reached : ∃ setup replay p reader session start eof,
    opening.Replayed m lines setup replay ∧
    RuntimeOpened options paths setup headerCommand deadline limits oldLimit p reader session start ∧
    let cfg := runtimeContext options setup replay p reader
    RecordedSession cfg (judge cfg) (firstCursor cfg session frames) start returned eof ∧
    closeRefused p eof = .ok () t

/-- Lift the finite acceptance proof through the actual raw startup and worker
    cleanup. Opening effects do not choose a replay, session or providers. The
    history producer supplies source/operating facts for the selected file. -/
theorem runWorker_complete {options startup profileBytes genesis live paths m lines
    headerCommand deadline limits oldLimit frames s} {judge : Context → Judgment}
    (opening : WorkerOpening options startup profileBytes genesis none live)
    (history : opening.Prefix m lines paths)
    (effects : OpeningEffects opening paths headerCommand deadline limits oldLimit)
    (operating : ∀ setup replay p reader session start, opening.Replayed m lines setup replay →
      RuntimeOpened options paths setup headerCommand deadline limits oldLimit p reader session start →
      live start →
      let cfg := runtimeContext options setup replay p reader
      ∃ positioned : Position, ∃ host : Host cfg positioned,
        positioned frames start ∧ EdgeDelivery cfg (judge cfg) positioned (firstCursor cfg session frames) start ∧
        (∀ (cell : InstallCell) value frames s t,
          (IO.mkRef value : IO InstallCell) s = .ok cell t → (host.refs frames).owns cell) ∧
        (∀ w, positioned [] w → At (closeRefused p) w (fun _ _ => True)))
    (initial : live s) :
    At (NU8Acceptance.runWorker options paths id .historical headerCommand deadline limits oldLimit) s
      (WorkerSession opening m lines paths headerCommand deadline limits oldLimit frames judge) := by
  unfold NU8Acceptance.runWorker
  simp only [opening.selected, Option.isSome_some, ↓reduceIte]
  apply (opening.prepare (paths := paths) (monitor := none) initial).bind
  rintro setup t ⟨ht,established⟩
  apply (finally_preserves (q := fun replay u => live u ∧ opening.Replayed m lines setup replay)
    (history.replay established ht) (fun _ w h =>
      (effects.stop setup established w h.1).weaken fun _ _ alive => ⟨alive,h.2⟩)).bind
  rintro replay u ⟨hu,replayed⟩
  simp only [NU8Acceptance.startup,pure_bind_io]
  obtain ⟨bytes,v,random,hv⟩ := effects.entropy u hu
  let session := bytes.toUInt64LE!.toNat
  obtain ⟨batch,w,owner,hw⟩ := effects.batch session v hv
  obtain ⟨p,z,modern,hz⟩ := effects.providers setup established batch w hw
  obtain ⟨reader,a,opened,ha⟩ := effects.reader z hz
  have reached : RuntimeOpened options paths setup headerCommand deadline limits oldLimit p reader session a :=
    ⟨u,v,w,z,bytes,batch,rfl,random,owner,modern,opened⟩
  obtain ⟨position,host,ready,edges,owned,close⟩ := operating setup replay p reader session a replayed reached ha
  have served := serve_complete host edges owned (initial := Retained.Controller.start session replay.controller.active.state) ready
  refine At.bind (p := fun b t => b = bytes ∧ t = v) ⟨bytes,v,random,rfl,rfl⟩ ?_
  rintro _ _ ⟨rfl,rfl⟩
  refine At.bind (p := fun b t => b = batch ∧ t = w) ⟨batch,w,owner,rfl,rfl⟩ ?_
  rintro _ _ ⟨rfl,rfl⟩
  refine At.bind (p := fun providers t => providers = p ∧ t = z) ⟨p,z,modern,rfl,rfl⟩ ?_
  intro selectedProvider selectedWorld eq
  obtain ⟨sameProvider,sameWorld⟩ := eq
  subst selectedProvider selectedWorld
  apply finally_preserves (p := fun returned t => position [] t ∧
    RecordedSession (runtimeContext options setup replay p reader) (judge (runtimeContext options setup replay p reader))
      (firstCursor (runtimeContext options setup replay p reader) session frames) a returned t)
  · simp only [← bind_assoc_io]
    refine At.bind (p := fun r t => r = reader ∧ t = a) ⟨reader,a,opened,rfl,rfl⟩ ?_
    rintro _ _ ⟨rfl,rfl⟩
    exact served
  · intro returned eof ⟨active,trace⟩
    obtain ⟨_,after,closed,_⟩ := close eof active
    exact ⟨(),after,closed,⟨setup,replay,p,reader,session,a,eof,replayed,reached,trace,closed⟩⟩

end Zcash.Runtime.NU8AcceptanceSession
