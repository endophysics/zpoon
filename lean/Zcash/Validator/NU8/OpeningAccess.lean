module

public import Zcash.Validator.NU8Core
public import Zcash.Experimental.NU8.Selection.Registry
public import Zcash.Runtime.NU8CapacityIO
import all Zcash.Validator.NU8Core
import all Std.Sync.Mutex
import all Init.System.IO
import all Init.System.ST
import all Init.Control.StateRef

@[expose] public section
namespace Zcash.Validator.NU8.Opening

open Zcash.Chain.Historical
open Zcash.Chain.Historical.Selection (Notice)
open Zcash.Experimental.NU8.Selection
open Zcash.Runtime.NU8Capacity
open Zcash.Validator.NU8Core

private def cellGet (cell : Std.Mutex α) : IO α := cell.ref.get
private def cellSet (cell : Std.Mutex α) (value : α) : IO Unit := cell.ref.set value

@[no_expose] def CellRead (cell : Std.Mutex α) (value : α) (s t : World) : Prop :=
  cellGet cell s = .ok value t

@[no_expose] def CellObserved (cell : Std.Mutex α) (value : α) (s : World) : Prop :=
  At (cellGet cell) s (fun actual _ => actual = value)

@[no_expose] def CellWrite (cell : Std.Mutex α) (value : α) (s t : World) : Prop :=
  cellSet cell value s = .ok () t

@[no_expose] def AtomicRan (cell : Std.Mutex α) (act : Std.AtomicT α IO β)
    (out : β) (s t : World) : Prop :=
  act cell.ref s = .ok out t

/-- Readback on the actual installation reference, not a reconstruction
of a live state from the public observation. -/
@[no_expose] def Installed (h : Handle check) (live : Live) (s : World) : Prop :=
  At (BaseIO.toEIO h.cell.ref.get : IO _) s (fun value _ => value = some live)

/-- Physical interception points for a serialized turn. No selector result
is provided by these facts. -/
structure ReadAccess (cell : Std.Mutex α) (value : α) (s read : World) : Prop where
  entered : ∃ t, (cell.mutex.lock : IO Unit) s = .ok () t ∧
    CellRead cell value t read

@[no_expose] def HandleRead (h : Handle check) (live : Live) (s read : World) : Prop :=
  ReadAccess h.cell (some live) s read

@[no_expose] def HandleUnlock (h : Handle check) (s t : World) : Prop :=
  (h.cell.mutex.unlock : IO Unit) s = .ok () t

@[no_expose] def HandleCleared (h : Handle check) (s t : World) : Prop :=
  CellWrite h.cell none s t

@[no_expose] def HandleBacked (h : Handle check) (cell : Std.Mutex (Option Live)) : Prop :=
  h.cell = cell

@[no_expose] def CutRead (cut : CheckedCut check) (live : Live) (s read : World) : Prop :=
  ReadAccess cut.cell (some live) s read

@[no_expose] def CutUnlock (cut : CheckedCut check) (s t : World) : Prop :=
  (cut.cell.mutex.unlock : IO Unit) s = .ok () t

@[no_expose] def CutCleared (cut : CheckedCut check) (s t : World) : Prop :=
  CellWrite cut.cell none s t

@[no_expose] def CutBacked (cut : CheckedCut check) (cell : Std.Mutex (Option Live)) : Prop :=
  cut.cell = cell

private theorem finally_ok {α β} {act : IO α} {dispose : IO β} {s t u out ignored}
    (body : act s = .ok out t) (cleanup : dispose t = .ok ignored u) :
    tryFinally act dispose s = .ok out u := by
  change EST.bind (instMonadFinallyEIO._aux_1 act (fun _ => dispose))
    (fun pair => EST.pure pair.1) s = _
  simp only [instMonadFinallyEIO._aux_1,EST.bind,body,cleanup,EST.pure]

private theorem atomic_ref_ok {α β} {cell : Std.Mutex α} {next : α → Std.AtomicT α IO β}
    {value : α} {s read finished t out}
    (access : ReadAccess cell value s read)
    (ran : AtomicRan cell (next value) out read finished)
    (unlocked : (cell.mutex.unlock : IO Unit) finished = .ok () t) :
    cell.atomically (m := IO) (fun ref => do
      let value ← (BaseIO.toEIO ref.get : IO α)
      next value ref) s = .ok out t := by
  obtain ⟨entry,lock,got⟩ := access.entered
  unfold Std.Mutex.atomically
  have reached := bind_run (act := cellGet cell) (next := fun value => next value cell.ref) got ran
  exact finally_ok (bind_run lock reached) unlocked

theorem atomic_ok {α β} {cell : Std.Mutex α} {next : α → Std.AtomicT α IO β}
    {value : α} {s read finished t out}
    (access : ReadAccess cell value s read)
    (ran : AtomicRan cell (next value) out read finished)
    (unlocked : (cell.mutex.unlock : IO Unit) finished = .ok () t) :
    cell.atomically (get >>= next) s = .ok out t := by
  exact atomic_ref_ok access ran unlocked

/-- The capability contains the exact checked tip, first-seen parent binding,
and handle identity. This equality is proof-only; the constructor is not
part of the typed validator API. -/
@[no_expose] def RetainedFor (h : NU8Core.Handle check) (live : Live) (tip : Tip) (parent : Retained) : Prop :=
  parent = NU8Core.atRank h.key live.session.book tip

theorem RetainedFor.rank {h : NU8Core.Handle check} {live tip parent}
    (bound : RetainedFor h live tip parent) : parent.rank = tip.rank := by
  cases bound
  rfl

theorem RetainedFor.state {h : NU8Core.Handle check} {live tip parent}
    (bound : RetainedFor h live tip parent) : parent.state = tip.path.image.phase := by
  cases bound
  rfl

/-- Checked rank lookup produces a capability tied to the same live handle,
including checked ancestors or siblings, independently of the active rank. -/
theorem retained_complete {h : NU8Core.Handle check} {live rank tip s read t}
    (access : HandleRead h live s read)
    (found : findTip live.session.book rank = some tip)
    (unlock : HandleUnlock h read t) :
    At (NU8Core.retained h rank) s (fun result finish =>
      finish = t ∧ ∃ parent, result = .ok parent ∧ RetainedFor h live tip parent) := by
  let parent := NU8Core.atRank h.key live.session.book tip
  refine ⟨.ok parent,t,?_,rfl,parent,rfl,rfl⟩
  unfold NU8Core.retained NU8Core.readLive
  refine atomic_ok access ?_ unlock
  change ((do
    let some tip := findTip live.session.book rank | return .error (.selection .unknownParent)
    return .ok (NU8Core.atRank h.key live.session.book tip)) : IO (Except Error Retained)) read = _
  rw [found]
  rfl

/-- The actual public `current` read returns the bound published occurrence. -/
theorem current_complete {h : NU8Core.Handle check} {live s read t}
    (access : HandleRead h live s read)
    (unlock : HandleUnlock h read t) :
    let path := live.session.book.current.active
    let tip : Tip := ⟨(path.frames.head?.map (·.request.rank)).getD 0,path⟩
    At (NU8Core.current h) s (fun result finish =>
      finish = t ∧ ∃ parent, result = .ok parent ∧ RetainedFor h live tip parent) := by
  dsimp only
  refine ⟨.ok _,t,?_,rfl,_,rfl,rfl⟩
  unfold NU8Core.current NU8Core.readLive
  exact atomic_ok access rfl unlock

/-- The submitted capability is indexed by the exact key and newly returned
selector owner. It does not assert authorization, only admission to checking. -/
@[no_expose] def SubmissionFor (h : NU8Core.Handle check) (after : Live) (x : Submission) : Prop :=
  x.key = h.key ∧ x.owner = owner after.session.book

/-- Public representation bounds, not a purported parse or successful
reception. The same bytes and local clock are passed unchanged to validation. -/
structure Receivable (source : Branch.Input) : Prop where
  time : source.receivedAt < 2^64
  nonempty : source.raw.isEmpty = false
  size : source.raw.size ≤ 2100000

@[no_expose] def registeredLive (before : Live) (n : Notice) : Live :=
  {before with session.book := (register before.session.book n).1}

@[no_expose] def ReceiveTurn (h : Handle check) (before : Live) (n : Notice) (s t : World) : Prop :=
  ∃ read compared written,
    HandleRead h before s read ∧
    (h.key.ptrEq h.key : IO Bool) read = .ok true compared ∧
    CellWrite h.cell (some (registeredLive before n)) compared written ∧
    HandleUnlock h written t

/-- Exact primitive effects of the reception turn. The pointer comparison
uses the key proved by `RetainedFor` or `SubmissionFor`; the write's value
is computed from the immutable notice and the original selector book. -/
structure ReceiveAccess (h : Handle check) (before : Live) (parent : Nat)
    (source : Branch.Input) (s t : World) : Prop where
  reached : ReceiveTurn h before ⟨parent,source⟩ s t
  present : Installed h (registeredLive before ⟨parent,source⟩) t

/-- Returned submission, exact original source, and the same providers and
authorization owner now bound to the selector's updated reception journal. -/
structure Received (h : NU8Core.Handle check) (before after : Live) (parent : Nat)
    (source : Branch.Input) (x : Submission) : Prop where
  bound : SubmissionFor h after x
  registered : (after.session.book,x.rank) = register before.session.book ⟨parent,source⟩
  original : x.source = source
  same : after = registeredLive before ⟨parent,source⟩
  parent : x.parent = parent

private theorem receiveAt_complete {h : NU8Core.Handle check} {before parent source s t}
    (range : Receivable source) (known : parent ≤ before.session.book.journal.notices.length)
    (effects : ReceiveAccess h before parent source s t) :
    At (NU8Core.receiveAt h h.key parent source) s (fun result finish =>
      finish = t ∧ ∃ after x, result = .ok x ∧ Received h before after parent source x ∧
        Installed h after finish) := by
  let got := register before.session.book ⟨parent,source⟩
  let after : Live := {before with session.book := got.1}
  let x : Submission := ⟨h.key,owner got.1,got.2,source,parent⟩
  obtain ⟨read,compared,written,entered,self,wrote,unlocked⟩ := effects.reached
  refine ⟨.ok x,t,?_,rfl,after,x,rfl,⟨⟨rfl,rfl⟩,by cases got; rfl,rfl,rfl,rfl⟩,effects.present⟩
  have admitted : Zcash.Experimental.NU8.Selection.receive before.session.book ⟨parent,source⟩ = .ok got := by
    have time : source.receivedAt < 18446744073709551616 := range.time
    simp [Zcash.Experimental.NU8.Selection.receive,Nat.not_lt_of_ge known,range.nonempty,
      Nat.not_lt_of_ge range.size,time,got]
  unfold NU8Core.receiveAt NU8Core.withLive
  refine atomic_ref_ok entered ?_ unlocked
  unfold AtomicRan
  simp only
  refine bind_run (t := compared) (a := (after,.ok x)) ?_ (bind_run (act := cellSet h.cell _) wrote rfl)
  apply bind_run (act := (h.key.ptrEq h.key : IO Bool)) self
  have size : decide (source.raw.size > 2100000) = false :=
    decide_eq_false (Nat.not_lt_of_ge range.size)
  simp only [↓reduceIte,range.nonempty,Nat.not_le_of_lt range.time,size,Bool.or_false,
    Bool.false_eq_true,admitted]
  rfl

theorem checkedRank_le {v p root book tip rank}
    (sound : Registry.Sound v p root book) (found : findTip book rank = some tip) :
    tip.rank ≤ book.journal.notices.length := by
  by_cases zero : tip.rank = 0
  · simp [zero]
  · have mem := List.mem_of_find?_eq_some found
    obtain ⟨notice,recorded,_⟩ := sound.first_of_tip mem zero
    exact (sound.journal.numbers tip.rank notice recorded).2

theorem Received.sameProviders {h : Handle check} {before after parent source x}
    (got : Received h before after parent source x) :
    after.old = before.old ∧ after.modern = before.modern ∧ after.session.batch = before.session.batch := by
  rw [got.same]
  exact ⟨rfl,rfl,rfl⟩

/-- Causal reception of admissible original bytes on a checked parent.
The caller supplies neither a successful `receive` nor a request packet. -/
theorem receive_complete {h : NU8Core.Handle check} {before tip parent source s t}
    (bound : RetainedFor h before tip parent)
    (known : tip.rank ≤ before.session.book.journal.notices.length)
    (range : Receivable source) (effects : ReceiveAccess h before tip.rank source s t) :
    At (NU8Core.receive h parent source) s (fun result finish =>
      finish = t ∧ ∃ after x, result = .ok x ∧ Received h before after tip.rank source x ∧
        Installed h after finish) := by
  cases bound
  exact receiveAt_complete range known effects

@[no_expose] def SubmissionBelongs (h : Handle check) (x : Submission) : Prop :=
  x.key = h.key

/-- Queuing behind an already observed original retains the exact parent
ordinal, but a check is still pending until that occurrence is checked.
The historical selector owner may have changed since parent reception. -/
theorem receiveAfter_complete {h : NU8Core.Handle check} {parent before source s t}
    (bound : SubmissionBelongs h parent)
    (known : parent.rank ≤ before.session.book.journal.notices.length)
    (range : Receivable source) (effects : ReceiveAccess h before parent.rank source s t) :
    At (NU8Core.receiveAfter h parent source) s (fun result finish =>
      finish = t ∧ ∃ after x, result = .ok x ∧ Received h before after parent.rank source x ∧
        Installed h after finish) := by
  unfold NU8Core.receiveAfter
  change parent.key = h.key at bound
  rw [bound]
  exact receiveAt_complete range known effects

/-- A fresh notice is immediately checkable at exactly the retained parent,
with arbitrary receipts distinguished from the preserved original bytes.
On re-observation the journal's first clock still applies, so this claim
deliberately uses freshness rather than treating a repeat as a new notice. -/
theorem Received.ready {h : NU8Core.Handle check} {before after tip source x}
    (got : Received h before after tip.rank source x)
    (tipFound : findTip before.session.book tip.rank = some tip)
    (fresh : Zcash.Chain.Historical.Selection.first before.session.book.journal ⟨tip.rank,source⟩ = none)
    (bounded : ∀ item ∈ before.session.book.tips, item.rank ≤ before.session.book.journal.notices.length)
    (range : Receivable source) (receipts : List Zcash.Primitives.Historical.Receipt) :
    checkedAt after.session.book (owner after.session.book) ⟨x.rank,⟨x.source,receipts⟩⟩ = .ok tip := by
  apply Registry.attempt_ready (n := ⟨tip.rank,source⟩)
  · have rank : x.rank = before.session.book.journal.notices.length + 1 := by
      have eq := congrArg Prod.snd got.registered
      simpa [register,Zcash.Chain.Historical.Selection.register,fresh] using eq
    rw [got.same]
    change findTip before.session.book x.rank = none
    apply List.find?_eq_none.mpr
    intro item mem
    have ne : item.rank ≠ x.rank := by rw [rank]; exact Nat.ne_of_lt (Nat.lt_succ_of_le (bounded item mem))
    simpa using ne
  · have eq := got.registered
    simp only [register,Zcash.Chain.Historical.Selection.register,fresh] at eq
    obtain ⟨next,rank⟩ := Prod.mk.inj eq
    rw [next,rank]
    simp [List.lookup]
  · rw [got.same]
    exact tipFound
  · rw [got.original]
    exact ⟨rfl,Nat.le_refl _,range.time⟩

@[no_expose] def cutState (live : Live) := live.forgetNomination
theorem cutState_book (live : Live) : (cutState live).session.book = live.session.book := by rfl
theorem cutState_batch (live : Live) : (cutState live).session.batch = live.session.batch := by rfl


/-- Checkpointing transfers the exact live state with only the transient
nomination cleared. The old installation reference is written to `none`. -/
theorem checkpoint_complete {h : NU8Core.Handle check} {before s read u written t cell}
    (access : HandleRead h before s read)
    (allocate : (Std.Mutex.new (some (cutState before)) : IO _) read = .ok cell u)
    (close : HandleCleared h u written)
    (unlock : HandleUnlock h written t) :
    At (NU8Core.checkpoint h) s (fun result finish => finish = t ∧
      ∃ cut : NU8Core.CheckedCut check, result = .ok cut ∧ CutBacked cut cell) := by
  refine ⟨.ok ⟨cell⟩,t,?_,rfl,⟨cell⟩,rfl,rfl⟩
  unfold NU8Core.checkpoint
  refine atomic_ok access ?_ unlock
  change ((do
    let cell ← (Std.Mutex.new (some (cutState before)) : IO _)
    cellSet h.cell none
    return .ok ⟨cell⟩) : IO (Except Error (CheckedCut check))) read = _
  exact bind_run allocate (bind_run close rfl)

/-- Cut reopening allocates a new handle and consumes the old cut. There is
no second startup, and all checked tips, retained originals and lifetime
batch authority remain in the transferred `Live` state. -/
theorem openCut_complete {cut : NU8Core.CheckedCut check} {before s read u written t key cell}
    (access : CutRead cut before s read)
    (fresh : (IO.mkRef () : IO _) read = .ok key u)
    (allocate : ∃ v, (Std.Mutex.new (some before) : IO _) u = .ok cell v ∧
      CutCleared cut v written)
    (unlock : CutUnlock cut written t)
    (present : CellObserved cell (some before) t) :
    At (NU8Core.openCut cut) s (fun result finish => finish = t ∧
      ∃ h, result = .ok h ∧ HandleBacked h cell ∧ Installed h before t) := by
  obtain ⟨_,made,consume⟩ := allocate
  refine ⟨.ok ⟨key,cell⟩,t,?_,rfl,⟨key,cell⟩,rfl,rfl,present⟩
  unfold NU8Core.openCut
  refine atomic_ok access ?_ unlock
  change ((do
    let h ← NU8Core.newHandle check before
    cellSet cut.cell none
    return .ok h) : IO (Except Error (Handle check))) read = _
  have opened : NU8Core.newHandle check before read = .ok ⟨key,cell⟩ _ :=
    bind_run fresh (bind_run made rfl)
  exact bind_run opened (bind_run consume rfl)

/-- A checked cut can reopen and reacquire an arbitrary previously checked
rank on the replacement handle. The read uses the retained table carried
by the cut, not the current rank or a second call to validation. -/
theorem reopen_retained_complete {cut : CheckedCut check} {before s read u written t key cell rank tip}
    (access : CutRead cut before s read)
    (fresh : (IO.mkRef () : IO _) read = .ok key u)
    (allocate : ∃ v, (Std.Mutex.new (some before) : IO _) u = .ok cell v ∧
      CutCleared cut v written)
    (unlock : CutUnlock cut written t)
    (present : CellObserved cell (some before) t)
    (found : findTip before.session.book rank = some tip)
    (next : ∃ entry finish, ReadAccess cell (some before) t entry ∧
      (cell.mutex.unlock : IO Unit) entry = .ok () finish) :
    At (show IO (Except Error (Handle check × Retained)) from do
      let .ok h ← NU8Core.openCut cut | return .error .stale
      let .ok parent ← NU8Core.retained h rank | return .error (.selection .unknownParent)
      return .ok (h,parent)) s (fun result _ =>
        ∃ h parent, result = .ok (h,parent) ∧ RetainedFor h before tip parent) := by
  obtain ⟨out,finish,opened,finishEq,h,rfl,cellEq,_⟩ := openCut_complete access fresh allocate unlock present
  subst finish
  obtain ⟨entry,done,locked,released⟩ := next
  change h.cell = cell at cellEq
  have read : HandleRead h before t entry := by unfold HandleRead; rwa [cellEq]
  have unlock : HandleUnlock h entry done := by unfold HandleUnlock; rwa [cellEq]
  obtain ⟨_,_,acquired,_,parent,rfl,bound⟩ := retained_complete read found unlock
  exact ⟨.ok (h,parent),_,bind_run opened (bind_run acquired rfl),h,parent,rfl,bound⟩

end Zcash.Validator.NU8.Opening
