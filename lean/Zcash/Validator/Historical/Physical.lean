-- Models only the synchronization, references and file primitives of the facade.
module

public import Zcash.Runtime.Historical.WorkerWorld
public import Zcash.Runtime.Report
public import Std.Sync.Mutex
import all Zcash.Runtime.Report
import all Init.System.IO
import all Init.System.ST
import all Init.Control.StateRef
import all Init.Control.Reader
import all Std.Sync.Mutex
meta import Lean

public section

-- Keep the pin-sensitive raw projections unnameable in the ordinary API;
-- they occur only inside the propositions about native effects.
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace Zcash.Validator.Historical.Proofs

open Zcash.Runtime Zcash.Runtime.Historical Zcash.Runtime.Historical.BranchProbe.WorkerReplay

abbrev FileSlot := Option (Except IO.Error (IO.FS.Handle × System.FilePath))

-- Lean 4.37 treats constructor/projection syntax as private even with
-- `import all`. Keep these pin-sensitive names at the primitive boundary.
local macro "mutexPrivate%" n:ident : term =>
  return Lean.mkIdent ((Lean.Name.num `_private.Std.Sync.Mutex 0) ++ `Std.Mutex ++ n.getId)
local macro "reportPrivate%" n:ident : term =>
  return Lean.mkIdent ((Lean.Name.num `_private.Zcash.Runtime.Report 0) ++ `Zcash.Runtime.Report ++ n.getId)

private def mutexRef (m : Std.Mutex α) : IO.Ref α := (mutexPrivate% ref) m

private def mutexValue (r : IO.Ref α) (m : Std.BaseMutex) : Std.Mutex α := (mutexPrivate% mk) r m

private def fileSlot (a : Report.Attempts) : IO.Ref FileSlot := (reportPrivate% Attempts.file) a

/-- Only the actual first allocations. In particular there is no constructor
for an arbitrary function on the IO world, or even for a nonempty document. -/
inductive Initial {V : Type} (admits : V → Prop) : {α : Type} → α → Prop where
  | live {v : V} (ok : admits v) : Initial admits (some v)
  | token : Initial admits ()
  | failed : Initial admits false
  | file : Initial admits (none : FileSlot)
  | stats : Initial admits ((reportPrivate% AttemptStats.mk) 0 0 0 0 none)
  | diagnostic : Initial admits (none : Option Report.Document)

/-- One command thread, one payload type and a closed family of writes.
Only a previously issued cell can be released. Merely knowing a base lock
is held does not authorize an arbitrary reference with that lock. -/
structure Store (V : Type) (update : V → V → Prop) where
  available : World → Prop
  admits : V → Prop
  advance : ∀ {x y}, admits x → update x y → admits y
  cell : Std.Mutex (Option V) → Option V → World → Prop
  admitted : ∀ {m x s}, cell m (some x) s → admits x
  held : Std.BaseMutex → World → Prop
  unchanged : World → World → Prop
  refl : ∀ s, unchanged s s
  trans : ∀ {s t u}, unchanged s t → unchanged t u → unchanged s u
  available_of : ∀ {s t}, unchanged s t → available s → available t
  cell_of : ∀ {m x s t}, unchanged s t → cell m x s → cell m x t
  held_of : ∀ {m s t}, unchanged s t → held m s → held m t
  allocate : ∀ {α : Type} {s}, available s → ∀ x : α, Initial admits x → ∃ r t,
    IO.mkRef x s = .mk r t ∧ unchanged s t
  mutex : ∀ {r : IO.Ref (Option V)} {x s t}, IO.mkRef (some x) s = .mk r t → available s → admits x →
    ∃ m u, Std.BaseMutex.new t = .mk m u ∧ cell (mutexValue r m) (some x) u ∧ unchanged t u
  enter : ∀ {m x s}, cell m x s → ∃ t u,
    m.mutex.lock s = .mk () t ∧ ((mutexRef m).get : BaseIO (Option V)) t = .mk x u ∧
      held m.mutex u ∧ available u
  leave : ∀ {m a old s}, cell m old a → held m.mutex s → ∀ x : Option V,
    (∀ v, x = some v → admits v) → ∃ t u,
    ((mutexRef m).set x : BaseIO Unit) s = .mk () t ∧ m.mutex.unlock t = .mk () u ∧ cell m x u ∧ available u ∧
    (∀ {other : Std.Mutex (Option V)} {last}, other.mutex ≠ m.mutex → cell other last s → cell other last u)
  freshMutex : ∀ {r : IO.Ref (Option V)} {x s t m u other},
    IO.mkRef (some x) s = .mk r t → Std.BaseMutex.new t = .mk m u → held other s → m ≠ other
  sameKey : ∀ {s} (r : IO.Ref Unit), available s → ∃ t,
    r.ptrEq (m := BaseIO) r s = .mk true t ∧ unchanged s t
  differentKey : ∀ {s} {a b : IO.Ref Unit}, a ≠ b → available s → ∃ t,
    a.ptrEq (m := BaseIO) b s = .mk false t ∧ unchanged s t

variable {V : Type} {update : V → V → Prop}

namespace Store

abbrev Cells (V : Type) := List (Std.Mutex (Option V))

/-- The issued, already empty cells that must survive this scope. -/
def Spent (memory : Store V update) (cells : Cells V) (s : World) : Prop :=
  ∀ m ∈ cells, memory.cell m none s

/-- Held or issued cells in the working store do not alias the frame. -/
def Apart (cells : Cells V) (mutex : Std.BaseMutex) : Prop :=
  ∀ m ∈ cells, m.mutex ≠ mutex

theorem Spent.transport {memory : Store V update} {cells s t}
    (spent : memory.Spent cells s) (same : memory.unchanged s t) : memory.Spent cells t :=
  fun m member => memory.cell_of same (spent m member)

/-- Native facts about issued cells and the reached lock/read prefix.
The no-write release law is used for probes of a framed empty cell;
it does not say what any validator action returns. Only disjoint mutexes
remain enterable while the selected cell is held. -/
structure FrameLaws (memory : Store V update) : Prop where
  separate : ∀ {m n x s}, memory.cell m none s → memory.cell n (some x) s → m.mutex ≠ n.mutex
  enter : ∀ {m x s r u}, memory.cell m x s →
    m.mutex.lock s = .mk () r → ((mutexRef m).get : BaseIO (Option V)) r = .mk x u →
    ∀ {other : Std.Mutex (Option V)} {y}, other.mutex ≠ m.mutex → memory.cell other y s → memory.cell other y u
  emptyUnlock : ∀ {m s r u}, memory.cell m none s →
    m.mutex.lock s = .mk () r → ((mutexRef m).get : BaseIO (Option V)) r = .mk none u →
    ∃ t, m.mutex.unlock u = .mk () t ∧ memory.unchanged s t

/-- A view of the same store with a disjoint, read-only spent frame.
Callback services in this view certify at their own reached boundaries
that they respect the frame. They are not granted access to its cells. -/
def withFrame (memory : Store V update) (laws : memory.FrameLaws) (cells : Cells V) : Store V update where
  available s := memory.available s ∧ memory.Spent cells s
  admits := memory.admits
  advance := memory.advance
  cell m x s := memory.cell m x s ∧ memory.Spent cells s ∧ Apart cells m.mutex
  admitted atCell := memory.admitted atCell.1
  held m s := memory.held m s ∧ memory.Spent cells s ∧ Apart cells m
  unchanged := memory.unchanged
  refl := memory.refl
  trans := memory.trans
  available_of same ready := ⟨memory.available_of same ready.1, ready.2.transport same⟩
  cell_of same atCell := ⟨memory.cell_of same atCell.1, atCell.2.1.transport same, atCell.2.2⟩
  held_of same locked := ⟨memory.held_of same locked.1, locked.2.1.transport same, locked.2.2⟩
  allocate ready := memory.allocate ready.1
  mutex write ready ok := by
    obtain ⟨r,t,alloc,first⟩ := memory.allocate ready.1 _ (.live ok)
    rw [write] at alloc
    cases alloc
    obtain ⟨m,u,opened,stored,last⟩ := memory.mutex write ready.1 ok
    have kept := ready.2.transport (memory.trans first last)
    exact ⟨m,u,opened,⟨stored,kept,fun other member => laws.separate (kept other member) stored⟩,last⟩
  enter atCell := by
    obtain ⟨r,u,lock,read,owns,ready⟩ := memory.enter atCell.1
    have kept : memory.Spent cells u :=
      fun other member => laws.enter atCell.1 lock read (atCell.2.2 other member) (atCell.2.1 other member)
    exact ⟨r,u,lock,read,⟨owns,kept,atCell.2.2⟩,ready,kept⟩
  leave old locked x ok := by
    obtain ⟨r,u,write,unlock,stored,ready,frame⟩ := memory.leave old.1 locked.1 x ok
    have kept : memory.Spent cells u :=
      fun other member => frame (locked.2.2 other member) (locked.2.1 other member)
    exact ⟨r,u,write,unlock,⟨stored,kept,old.2.2⟩,⟨ready,kept⟩,
      fun different other => ⟨frame different other.1,kept,other.2.2⟩⟩
  freshMutex alloc opened locked := memory.freshMutex alloc opened locked.1
  sameKey key ready := memory.sameKey key ready.1
  differentKey different ready := memory.differentKey different ready.1

theorem scoped_live {memory : Store V update} {laws cells m x s}
    (live : memory.cell m (some x) s) (frame : memory.Spent cells s) :
    (memory.withFrame laws cells).cell m (some x) s :=
  ⟨live,frame,fun other member => laws.separate (frame other member) live⟩

end Store

/-- Primitive cleanup of this particular spool at its reached exit. The
optional file is read and detached by the production `swap`; if present it
is removed at that returned world. -/
structure SpoolClose (memory : Store V update) (spool : Report.Attempts) (s : World) : Prop where
  physical : ∃ (old : FileSlot) (t : World),
    ((fileSlot spool).swap none : BaseIO FileSlot) s = .mk old t ∧
    memory.unchanged s t ∧
    ∀ file path, old = some (.ok (file,path)) → ∃ u,
      IO.FS.removeFile path t = .ok () u ∧ memory.unchanged t u

theorem bindIO {α β} (act : IO α) (f : α → IO β) (s : World) :
    (act >>= f) s = EST.bind act f s := rfl

theorem pureIO (x : α) (s : World) : (pure x : IO α) s = .ok x s := by
  change EST.pure x s = _
  exact rfl

theorem lifted {act : BaseIO α} {s a t} (run : act s = .mk a t) :
    (liftM act : IO α) s = .ok a t := by
  change BaseIO.toEIO act s = _
  simp only [BaseIO.toEIO, run]

theorem finallyIO {α β} {act : IO α} {finish : IO β} {s a t b u}
    (run : act s = .ok a t) (cleanup : finish t = .ok b u) :
    (try act finally finish) s = .ok a u := by
  change (EST.bind (MonadFinally.tryFinally' act (fun _ => finish)) _) s = _
  simp [EST.bind, MonadFinally.tryFinally', run, cleanup, EST.pure]

theorem finallyIO_trace {α β} {act : IO α} {finish : IO β} {s a t}
    (ran : (try act finally finish) s = .ok a t) :
    ∃ u b, act s = .ok a u ∧ finish u = .ok b t := by
  change (EST.bind (MonadFinally.tryFinally' act (fun _ => finish)) _) s = _ at ran
  cases h : act s with
  | error e u =>
    cases cleanup : finish u <;>
      simp [EST.bind,MonadFinally.tryFinally',h,cleanup] at ran
  | ok r u =>
    cases cleanup : finish u with
    | error => simp [EST.bind,MonadFinally.tryFinally',h,cleanup] at ran
    | ok b v =>
      have actual : (EST.Out.ok r v : EST.Out IO.Error IO.RealWorld α) = EST.Out.ok a t := by
        simpa [EST.bind,MonadFinally.tryFinally',h,cleanup,EST.pure] using ran
      obtain ⟨rfl,rfl⟩ := EST.Out.ok.inj actual
      exact ⟨u,b,rfl,cleanup⟩

theorem finallyIO_readback {α β} {act : IO α} {finish : IO β} {s a t}
    (ran : (try act finally finish) s = .ok a t) :
    ∃ u, act s = .ok a u := by
  obtain ⟨u,_,body,_⟩ := finallyIO_trace ran
  exact ⟨u,body⟩

theorem Store.new_at {memory : Store V update} {s} (ready : memory.available s) (x : V) (ok : memory.admits x) :
    ∃ m t, (Std.Mutex.new (some x) : BaseIO (Std.Mutex (Option V))) s = .mk m t ∧ memory.cell m (some x) t ∧
      memory.unchanged s t ∧ (∀ other, memory.held other s → m.mutex ≠ other) := by
  obtain ⟨r,u,alloc,first⟩ := memory.allocate ready (some x) (.live ok)
  obtain ⟨m,t,new,cell,last⟩ := memory.mutex alloc ready ok
  refine ⟨mutexValue r m,t,?_,cell,memory.trans first last,fun other held => memory.freshMutex alloc new held⟩
  unfold Std.Mutex.new
  have bindST {β γ : Type} {a : BaseIO β} {f : β → BaseIO γ} (s : World) :
      (a >>= f) s = ST.bind a f s := rfl
  have pureST {β : Type} (a : β) (s : World) : (pure a : BaseIO β) s = .mk a s := rfl
  simp only [bindST, ST.bind, alloc, new, pureST, mutexValue]

theorem atomicBind (x : Std.AtomicT σ IO α) (f : α → Std.AtomicT σ IO β) (r : IO.Ref σ) :
    (x >>= f) r = (x r >>= fun a => f a r) := by rfl

theorem atomicGet (r : IO.Ref σ) : (get : Std.AtomicT σ IO σ) r = (r.get : IO σ) := by rfl

theorem atomicSet (r : IO.Ref σ) (x : σ) : (set x : Std.AtomicT σ IO PUnit) r = (r.set x : IO Unit) := by rfl

theorem atomicLift (x : IO α) (r : IO.Ref σ) : (liftM x : Std.AtomicT σ IO α) r = x := by rfl

theorem atomicPure (x : α) (r : IO.Ref σ) : (pure x : Std.AtomicT σ IO α) r = (pure x : IO α) := by rfl

theorem mutexAtomic (m : Std.Mutex σ) (act : Std.AtomicT σ IO α) :
    m.atomically act = (try (do
      let _ ← (liftM m.mutex.lock : IO Unit)
      act (mutexRef m))
      finally (liftM m.mutex.unlock : IO Unit)) := by rfl

/-- The spool passed to the command has precisely the two initial allocations
of the native wrapper. This does not claim that its lazily opened file exists. -/
def SpoolStart (s : World) (spool : Report.Attempts) (t : World) : Prop :=
  ∃ file stats u, IO.mkRef (none : FileSlot) s = .mk file u ∧
    IO.mkRef ({} : reportPrivate% AttemptStats) u = .mk stats t ∧
    spool = (reportPrivate% Attempts.mk) file stats 0

/-- Opens the wrapper's actual two reference cells and proves that cleanup
returns the computed value. The body provides file service only at its
reached acknowledged cut, not at every possible result or every world. -/
theorem withAttempts_at {memory : Store V update} {α : Type} {s : World}
    {act : Report.Attempts → IO α} {post : α → World → Prop}
    (ready : memory.available s)
    (body : ∀ spool t, SpoolStart s spool t → memory.unchanged s t → memory.available t →
      At (act spool) t (fun out u => SpoolClose memory spool u ∧
        ∀ v, memory.unchanged u v → post out v)) :
    At (Report.withAttempts act 0) s post := by
  obtain ⟨file,t,allocate,init⟩ := memory.allocate ready (none : FileSlot) .file
  obtain ⟨stats,u,statsAt,more⟩ := memory.allocate (memory.available_of init ready) ({} : reportPrivate% AttemptStats) .stats
  let spool : Report.Attempts := (reportPrivate% Attempts.mk) file stats 0
  have both := memory.trans init more
  obtain ⟨out,v,ran,⟨old,w,swap,frame,remove⟩,done⟩ :=
    body spool u ⟨file,stats,t,allocate,statsAt,rfl⟩ both (memory.available_of both ready)
  have complete : ∃ z, (do
      if let some (.ok (_,path)) ← file.swap (m := IO) none then
        try IO.FS.removeFile path catch e =>
          discard <| (IO.eprintln s!"attempt spool cleanup: {e}").toBaseIO) v = .ok () z ∧
      memory.unchanged v z := by
    change ∃ z, (file.swap (m := IO) none >>= _) v = .ok () z ∧ memory.unchanged v z
    change ((file.swap none : BaseIO FileSlot) v = _) at swap
    have swapped : (file.swap none : IO FileSlot) v = .ok old w := lifted swap
    simp only [bindIO, EST.bind, swapped]
    cases old with
    | none => exact ⟨w,rfl,frame⟩
    | some value =>
      cases value with
      | error => exact ⟨w,rfl,frame⟩
      | ok pair =>
        obtain ⟨z,removed,same⟩ := remove pair.1 pair.2 (by cases pair; rfl)
        refine ⟨z,?_,memory.trans frame same⟩
        cases pair
        change EST.tryCatch _ _ w = .ok () z
        simp only [EST.tryCatch, removed]
  obtain ⟨z,cleanup,frame'⟩ := complete
  refine ⟨out,z,?_,done z frame'⟩
  unfold Report.withAttempts
  simp only [bindIO, EST.bind, lifted allocate]
  apply finallyIO _ cleanup
  simp only [bindIO, EST.bind, lifted statsAt]
  exact ran

/-- Removing the spool lifetime from a successful return preserves the
actual invocation and reached world. This is readback, not a second run. -/
theorem withAttempts_readback {memory : Store V update} {s : World}
    {act : Report.Attempts → IO α} {answer t}
    (ready : memory.available s) (ran : Report.withAttempts act 0 s = .ok answer t) :
    ∃ spool u v, SpoolStart s spool u ∧ memory.available u ∧ act spool u = .ok answer v := by
  obtain ⟨file,v,allocate,init⟩ := memory.allocate ready (none : FileSlot) .file
  obtain ⟨stats,u,statsAt,more⟩ := memory.allocate (memory.available_of init ready)
    ({} : reportPrivate% AttemptStats) .stats
  let spool : Report.Attempts := (reportPrivate% Attempts.mk) file stats 0
  unfold Report.withAttempts at ran
  simp only [bindIO,EST.bind,lifted allocate] at ran
  obtain ⟨w,body⟩ := finallyIO_readback ran
  simp only [bindIO,EST.bind,lifted statsAt] at body
  exact ⟨spool,u,w,⟨file,stats,v,allocate,statsAt,rfl⟩,memory.available_of (memory.trans init more) ready,body⟩

end Zcash.Validator.Historical.Proofs
