import Zcash.Validator.Historical.FacadeSession

namespace Zcash.Validator.Historical.Proofs

open Zcash.Chain.Historical Zcash.Chain.Historical.Branch
open Zcash.Runtime.Historical Zcash.Runtime.Historical.BranchProbe WorkerReplay
open Zcash.Primitives.Historical (Job Receipt)

local macro "historical%" n:ident : term =>
  return Lean.mkIdent ((Lean.Name.num `_private.Zcash.Validator.Historical 0) ++
    `Zcash.Validator.Historical ++ n.getId.eraseMacroScopes)
local macro "unfoldHistorical " n:ident : tactic => do
  let id := Lean.mkIdent ((Lean.Name.num `_private.Zcash.Validator.Historical 0) ++
    `Zcash.Validator.Historical ++ n.getId.eraseMacroScopes)
  `(tactic| unfold $id:ident)
local macro "sessionPrivate%" n:ident : term => return Lean.mkIdent ((Lean.Name.num
  `_private.Zcash.Validator.Historical.FacadeSession 0) ++ `Zcash.Validator.Historical.Proofs ++ n.getId)
local macro "mutexRef" : term => return Lean.mkIdent ((Lean.Name.num
  `_private.Zcash.Validator.Historical.Physical 0) ++ `Zcash.Validator.Historical.Proofs.mutexRef)
local notation "handleCell" => (historical% Handle.cell)
local notation "handleKey" => (historical% Handle.key)
local notation "cutCell" => (historical% CheckedCut.cell)

private theorem withLive_keep {memory sdk root h i s} {α : Type}
    {action : RawLive → SelectionProbe.Session → IO (RawLive × Except Error α)}
    {meaning : Except Error α → Prop} (liveAt : LiveAt memory sdk root h i s)
    (body : ∀ live, SelectedAt i live → ∀ u,
      memory.held (handleCell h).mutex u → memory.available u →
      At (action live i.run) u (fun out t => out.1 = live ∧ meaning out.2 ∧
        memory.held (handleCell h).mutex t)) :
    At ((historical% withLive) h action) s (fun out t => meaning out ∧ LiveAt memory sdk root h i t) := by
  obtain ⟨live,cell,selected⟩ := liveAt.storage
  refine (withLive_at cell selected.2.1 ?_).weaken (by rintro _ _ ⟨_,_,cert⟩; exact cert)
  intro u locked ready
  refine (body live selected u locked ready).weaken ?_
  rintro ⟨after,out⟩ _ ⟨same,result,held⟩
  exact ⟨⟨held,by change after = live at same; rw [same]; exact .keep⟩,fun _ stored _ => ⟨result,(sessionPrivate% LiveAt.mk)
    ⟨live,same ▸ stored,selected⟩ liveAt.selection liveAt.registry⟩⟩

/-- `current` reads the installed path even if neither a new attempt nor a
registry lookup has been made. Its public value belongs to the live owner. -/
structure CurrentAt (h : Handle) (i : Index) (value : Retained) : Prop where
  owner : (historical% Retained.key) value = handleKey h
  rank : value.rank = i.rank
  state : value.state = i.state
  source : value.source = i.book.current.active.records.head?.map (·.source)
  parent : value.parent = (i.book.notices.lookup i.rank).map (·.parent)

theorem current_complete {memory sdk root h i s} (liveAt : LiveAt memory sdk root h i s) :
    At (current h) s (fun out t => ∃ value,
      out = .ok value ∧ CurrentAt h i value ∧ LiveAt memory sdk root h i t) := by
  unfold current
  refine (withLive_keep (meaning := fun out => ∃ value, out = .ok value ∧ CurrentAt h i value)
    liveAt ?_).weaken ?_
  · intro live selected u locked _
    have rank : RawLive.rank live = i.rank := (congrArg Index.rank selected.1).symm
    exact At.pure ⟨rfl,⟨_,rfl,rfl,rank,rfl,rfl,by rw [← rank]; rfl⟩,locked⟩
  · rintro out t ⟨⟨value,result,capability⟩,kept⟩
    exact ⟨value,result,capability,kept⟩

/-- A retained rank can carry a different issuance journal. Only the
original inputs, state and rank on this owner determine its capability. -/
theorem CurrentAt.retained {h i value path} (current : CurrentAt h i value)
    (registered : Selection.findTip i.book i.rank = some ⟨i.rank,path⟩)
    (originals : Selection.originals i.book.current.active = Selection.originals path)
    (state : i.state = path.state) : RetainedAt h i value path := by
  refine (sessionPrivate% RetainedAt.mk) current.owner ?_ (current.state.trans state) (current.source.trans ?_) ?_
  · simpa only [current.rank] using registered
  · simpa [Selection.originals] using congrArg List.getLast? originals
  · simpa only [current.rank] using current.parent

theorem retained_absent {memory sdk root h i s rank} (liveAt : LiveAt memory sdk root h i s)
    (absent : Selection.findTip i.book rank = none) :
    At (retained h rank) s (fun out t => out = .error (.selection .unknownParent) ∧
      LiveAt memory sdk root h i t) := by
  unfold retained
  apply withLive_keep liveAt
  intro live _ u locked _
  have exactResult : (historical% atRank) h i.book rank = .error (.selection .unknownParent) := by
    unfoldHistorical atRank
    simp only [absent]
    rfl
  rw [exactResult]
  exact At.pure ⟨rfl,rfl,locked⟩

/-- Owner, generation and revision only. Having a fresh token does not
establish that its notice is still pending or its parent is retained. -/
structure SubmissionFresh (h : Handle) (i : Index) (x : Submission) : Prop where
  owner : (historical% Submission.key) x = handleKey h
  generation : (historical% Submission.generation) x = i.generation
  revision : (historical% Submission.revision) x = i.revision

theorem ReceivedAt.fresh {h i x path} (received : ReceivedAt h i x path) : SubmissionFresh h i x :=
  ⟨received.key,received.generation,received.revision⟩

/-- A second fresh registration invalidates the first submission even
though the active generation and all checked tips are unchanged. -/
theorem RegisteredAt.prior_stale {h i j old path parent input x}
    (fresh : RegisteredAt i j parent input x) (received : ReceivedAt h i old path) :
    ¬ SubmissionFresh h j old := by
  intro current
  have same := received.revision.symm.trans current.revision
  exact Nat.ne_of_lt (Nat.lt_succ_self i.revision) (same.trans fresh.revision)

theorem ReceivedAt.notFresh_ofSeparateOwners {h old i j x path}
    (received : ReceivedAt old i x path) (different : SeparateOwners h old) : ¬ SubmissionFresh h j x :=
  fun fresh => different (fresh.owner.symm.trans received.key)

theorem ReceivedAt.notFresh_ofGeneration {h i j x path} (received : ReceivedAt h i x path)
    (retired : i.generation ≠ j.generation) : ¬ SubmissionFresh h j x :=
  fun fresh => retired (received.generation.symm.trans fresh.generation)

theorem ReceivedAt.notFresh_ofRevision {h i j x path} (received : ReceivedAt h i x path)
    (retired : i.revision ≠ j.revision) : ¬ SubmissionFresh h j x :=
  fun fresh => retired (received.revision.symm.trans fresh.revision)

private theorem owns_at {memory : Memory} {h i x u} (ready : memory.available u) :
    ∃ b v, (historical% owns) h i.book x u = .ok b v ∧ memory.unchanged u v ∧
      (b = true ↔ SubmissionFresh h i x) := by
  classical
  unfoldHistorical owns
  by_cases owner : (historical% Submission.key) x = handleKey h
  · obtain ⟨v,key,transfer⟩ := memory.sameKey (handleKey h) ready
    have ptr : ((handleKey h).ptrEq ((historical% Submission.key) x) : IO Bool) u = .ok true v := by
      rw [owner]
      exact lifted key
    refine ⟨((historical% Submission.generation) x == i.generation &&
      (historical% Submission.revision) x == i.revision),v,?_,transfer,?_⟩
    · simp only [bindIO, EST.bind, ptr, pureIO, Bool.and_true]
    · simp only [Bool.and_eq_true, beq_iff_eq]
      exact ⟨fun both => ⟨owner,both.1,both.2⟩,fun fresh => ⟨fresh.generation,fresh.revision⟩⟩
  · obtain ⟨v,key,transfer⟩ := memory.differentKey (Ne.symm owner) ready
    have ptr : ((handleKey h).ptrEq ((historical% Submission.key) x) : IO Bool) u = .ok false v :=
      lifted key
    exact ⟨false,v,by simp only [bindIO, EST.bind, ptr, pureIO, Bool.and_false],transfer,
      ⟨fun impossible => Bool.noConfusion impossible,fun fresh => (owner fresh.owner).elim⟩⟩

/-- Residual authorization is not issued for a local session. The pure
registry lookup must still find a pending submission and retained parent. -/
def ResidualReady (h : Handle) (i : Index) (x : Submission) : Prop :=
  SubmissionFresh h i x ∧ ∃ c a, Selection.checkedAt i.book x.rank ⟨x.source,[]⟩ = .ok (c,a)

def ResidualAt (h : Handle) (i : Index) (x : Submission) (out : Except Error (List Job)) : Prop :=
  (ResidualReady h i x → out = .ok []) ∧ (¬ ResidualReady h i x → out = .error .stale)

theorem ReceivedAt.residualReady {h i x path} (received : ReceivedAt h i x path) : ResidualReady h i x := by
  obtain ⟨original,registered,associated⟩ := received.registered
  exact ⟨received.fresh,⟨⟨path,i.generation⟩,⟨x.source,[]⟩,by
    simp [Selection.checkedAt, received.pending, registered, associated, received.parent, pure, Except.pure]⟩⟩

/-- Both local outcomes preserve the entire live index, including counters
and delivery diagnostics. No preparation or spool service is reached. -/
theorem residual_local {memory sdk root h i s} (liveAt : LiveAt memory sdk root h i s) (x : Submission) :
    At (residual h x) s (fun out t => ResidualAt h i x out ∧ LiveAt memory sdk root h i t) := by
  unfold residual
  apply withLive_keep liveAt
  intro live selected u locked ready
  obtain ⟨b,v,owned,transfer,fresh⟩ := owns_at (h := h) (i := i) (x := x) ready
  apply bind_at owned
  have held := memory.held_of transfer locked
  cases b with
  | false =>
    exact At.pure ⟨rfl,⟨fun eligible => (Bool.false_ne_true (fresh.mpr eligible.1)).elim,fun _ => rfl⟩,held⟩
  | true =>
    cases lookup : Selection.checkedAt i.book x.rank ⟨x.source,[]⟩ with
    | error err =>
      simp only [↓reduceIte]
      refine At.pure ⟨rfl,⟨?_,fun _ => rfl⟩,held⟩
      rintro ⟨_,c,a,result⟩
      rw [lookup] at result
      cases result
    | ok pair =>
      obtain ⟨c,a⟩ := pair
      obtain ⟨localSelection⟩ := liveAt.selection
      have mode : (RawLive.provider live).config = some (.local sdk) :=
        (congrArg (fun p : Providers => p.config) (congrArg Index.provider selected.1)).symm.trans
          localSelection.startup.selected
      change live.provider.config = _ at mode
      simp only [↓reduceIte, mode, Option.any, Bool.false_eq_true]
      exact At.pure ⟨rfl,⟨fun _ => rfl,fun no => (no ⟨fresh.mp rfl,c,a,lookup⟩).elim⟩,held⟩

theorem residual_complete {memory sdk root h i s x path} (liveAt : LiveAt memory sdk root h i s)
    (received : ReceivedAt h i x path) :
    At (residual h x) s (fun out t => out = .ok [] ∧ LiveAt memory sdk root h i t) :=
  (residual_local liveAt x).weaken fun _ _ result => ⟨result.1.1 received.residualReady,result.2⟩

theorem residual_stale {memory sdk root h i s x} (liveAt : LiveAt memory sdk root h i s)
    (stale : ¬ ResidualReady h i x) :
    At (residual h x) s (fun out t => out = .error .stale ∧ LiveAt memory sdk root h i t) :=
  (residual_local liveAt x).weaken fun _ _ result => ⟨result.1.2 stale,result.2⟩

theorem residual_foreign {memory sdk root h old i j s x path} (liveAt : LiveAt memory sdk root h j s)
    (different : SeparateOwners h old) (prior : ReceivedAt old i x path) :
    At (residual h x) s (fun out t => out = .error .stale ∧ LiveAt memory sdk root h j t) :=
  residual_stale liveAt fun ready => prior.notFresh_ofSeparateOwners different ready.1

theorem validateHybrid_stale {memory sdk root h i s x} (liveAt : LiveAt memory sdk root h i s)
    (stale : ¬ SubmissionFresh h i x) (receipts : List Receipt) (budget : Nat := 1) :
    At (validateHybrid h x receipts budget) s (fun out t => out = .error .stale ∧ LiveAt memory sdk root h i t) := by
  unfold validateHybrid
  unfoldHistorical checkInput
  apply withLive_keep liveAt
  intro live _ u locked ready
  obtain ⟨b,v,owned,transfer,fresh⟩ := owns_at (h := h) (i := i) (x := x) ready
  have notOwned : b = false := Bool.eq_false_iff.mpr (stale ∘ fresh.mp)
  subst b
  apply bind_at owned
  exact At.pure ⟨rfl,rfl,memory.held_of transfer locked⟩

theorem validateHybrid_empty (h : Handle) (x : Submission) (budget : Nat := 1) :
    validateHybrid h x [] budget = validate h x budget := rfl

theorem validate_stale {memory sdk root h i s x} (liveAt : LiveAt memory sdk root h i s)
    (stale : ¬ SubmissionFresh h i x) (budget : Nat := 1) :
    At (validate h x budget) s (fun out t => out = .error .stale ∧ LiveAt memory sdk root h i t) :=
  validateHybrid_stale liveAt stale [] budget

theorem validate_foreign {memory sdk root h old i j s x path} (liveAt : LiveAt memory sdk root h j s)
    (different : SeparateOwners h old) (prior : ReceivedAt old i x path) (budget : Nat := 1) :
    At (validate h x budget) s (fun out t => out = .error .stale ∧ LiveAt memory sdk root h j t) :=
  validate_stale liveAt (prior.notFresh_ofSeparateOwners different) budget

/-- The actual new owner refuses pre-transfer submissions under the
allocator's distinct-key supply. Any ticket is stale immediately after
reopen because the checked cut has no saved nomination. -/
theorem openCut_retires_capabilities {memory sdk root cut i s} (checked : CutAt memory sdk root cut i s) :
    At (openCut cut) s (fun out t => ∃ h,
      out = .ok h ∧ LiveAt memory sdk root h i t ∧ CutSpent memory cut t ∧
      (∀ old j x path, ReopenKeySupply memory cut s old → ReceivedAt old j x path → ∀ budget,
        At (validate h x budget) t (fun answer u => answer = .error .stale ∧ LiveAt memory sdk root h i u)) ∧
      (∀ ticket budget, At (install h ticket budget) t
        (fun answer u => answer = .error .stale ∧ LiveAt memory sdk root h i u))) := by
  refine (openCut_complete checked).weaken ?_
  rintro _ _ ⟨h,returned,live,spent,fresh⟩
  exact ⟨h,returned,live,spent,
    fun old _ _ _ supply issued budget => validate_foreign live (fresh old supply) issued budget,
    fun ticket budget => install_stale_without_nomination live checked.noTicket ticket budget⟩

/-- A nonempty external receipt list is refused in local mode, unless the
ownership/freshness test has already made the command stale. Neither path
starts a validation attempt. -/
theorem validateHybrid_nonempty {memory sdk root h i s x receipts} (liveAt : LiveAt memory sdk root h i s)
    (nonempty : receipts ≠ []) (budget : Nat := 1) :
    At (validateHybrid h x receipts budget) s (fun out t =>
      ((SubmissionFresh h i x → out = .error (.unsupported .mode "external receipts")) ∧
        (¬ SubmissionFresh h i x → out = .error .stale)) ∧ LiveAt memory sdk root h i t) := by
  unfold validateHybrid
  unfoldHistorical checkInput
  apply withLive_keep liveAt
  intro live selected u locked ready
  obtain ⟨b,v,owned,transfer,fresh⟩ := owns_at (h := h) (i := i) (x := x) ready
  apply bind_at owned
  have held := memory.held_of transfer locked
  cases b with
  | false =>
    exact At.pure ⟨rfl,⟨fun eligible => (Bool.false_ne_true (fresh.mpr eligible)).elim,fun _ => rfl⟩,held⟩
  | true =>
    obtain ⟨localSelection⟩ := liveAt.selection
    have mode : (RawLive.provider live).config = some (.local sdk) :=
      (congrArg (fun p : Providers => p.config) (congrArg Index.provider selected.1)).symm.trans
        localSelection.startup.selected
    change live.provider.config = _ at mode
    have nonemptyBit : receipts.isEmpty = false := by cases receipts <;> simp_all
    simp only [↓reduceIte, nonemptyBit, Bool.not_false, mode]
    exact At.pure ⟨rfl,⟨fun _ => rfl,fun stale => (stale (fresh.mp rfl)).elim⟩,held⟩

-- A read of an empty cell returns without a write. This service is
-- restricted to the lock and empty read reached from the entry world.
/-- A pure lock/read-empty/unlock path. No assumption about a public
command, next owner or validator result is made by this frame. -/
def EmptyFrame (memory : Memory) (m : Std.Mutex (Option RawLive)) (s : World) : Prop :=
  ∀ v u, m.mutex.lock s = .mk () v →
    ((mutexRef m).get : BaseIO (Option RawLive)) v = .mk none u →
    ∃ t, m.mutex.unlock u = .mk () t ∧ memory.unchanged s t

def HandleFrame (memory : Memory) (h : Handle) (s : World) : Prop := EmptyFrame memory (handleCell h) s

def CutFrame (memory : Memory) (cut : CheckedCut) (s : World) : Prop := EmptyFrame memory (cutCell cut) s

private theorem emptyFrame_at {memory : Memory} {m : Std.Mutex (Option RawLive)} {s}
    {act : Std.AtomicT (Option RawLive) IO α} {answer : α}
    (spent : memory.cell m none s) (frame : EmptyFrame memory m s)
    (body : ∀ v u, ((mutexRef m).get : BaseIO (Option RawLive)) v = .mk none u →
      act (mutexRef m) v = .ok answer u) :
    At (m.atomically act) s (fun out t => out = answer ∧ memory.unchanged s t) := by
  obtain ⟨v,u,lock,read,_,_⟩ := memory.enter spent
  obtain ⟨t,unlock,kept⟩ := frame v u lock read
  refine ⟨answer,t,?_,rfl,kept⟩
  rw [mutexAtomic]
  apply finallyIO _ (lifted unlock)
  simp only [bindIO, EST.bind, lifted lock, body v u read]

theorem HandleSpent.frameService {memory h s} (spent : HandleSpent memory h s)
    (laws : memory.FrameLaws) : HandleFrame memory h s :=
  fun _ _ lock read => laws.emptyUnlock spent lock read

theorem CutSpent.frameService {memory cut s} (spent : CutSpent memory cut s)
    (laws : memory.FrameLaws) : CutFrame memory cut s :=
  fun _ _ lock read => laws.emptyUnlock spent lock read

private theorem withLive_transferred {memory h s α}
    (spent : HandleSpent memory h s) (frame : HandleFrame memory h s)
    (action : RawLive → SelectionProbe.Session → IO (RawLive × Except Error α)) :
    At ((historical% withLive) h action) s (fun out t => out = .error .closed ∧ memory.unchanged s t) := by
  unfoldHistorical withLive
  apply emptyFrame_at spent frame
  intro v u read
  have readIO : ((mutexRef (handleCell h)).get : IO (Option RawLive)) v = .ok none u := lifted read
  simp only [atomicBind, atomicGet, bindIO, EST.bind, readIO, atomicPure, pureIO]

theorem observe_transferred {memory h s} (spent : HandleSpent memory h s) (frame : HandleFrame memory h s) :
    At (observe h) s (fun out t => out = .error .closed ∧ memory.unchanged s t) :=
  withLive_transferred spent frame _

theorem current_transferred {memory h s} (spent : HandleSpent memory h s) (frame : HandleFrame memory h s) :
    At (current h) s (fun out t => out = .error .closed ∧ memory.unchanged s t) :=
  withLive_transferred spent frame _

theorem openCut_transferred {memory cut s} (spent : CutSpent memory cut s) (frame : CutFrame memory cut s) :
    At (openCut cut) s (fun out t => out = .error .closed ∧ memory.unchanged s t) := by
  unfold openCut
  apply emptyFrame_at spent frame
  intro v u read
  have readIO : ((mutexRef (cutCell cut)).get : IO (Option RawLive)) v = .ok none u := lifted read
  simp only [atomicBind, atomicGet, bindIO, EST.bind, readIO, atomicPure, pureIO]

/-- Operations on an already spent capability terminate on the empty
read. `close` is idempotent while other commands report `closed`. -/
inductive SpentProbe : {α : Type} → SpentCapability → IO (Except Error α) → Except Error α → Prop where
  | observe (h : Handle) : SpentProbe (.handle h) (Historical.observe h) (.error .closed)
  | current (h : Handle) : SpentProbe (.handle h) (Historical.current h) (.error .closed)
  | retained (h : Handle) (rank : Nat) : SpentProbe (.handle h) (Historical.retained h rank) (.error .closed)
  | receive (h : Handle) (parent : Retained) (input : Input) :
      SpentProbe (.handle h) (Historical.receive h parent input) (.error .closed)
  | residual (h : Handle) (x : Submission) : SpentProbe (.handle h) (Historical.residual h x) (.error .closed)
  | validate (h : Handle) (x : Submission) (budget : Nat) :
      SpentProbe (.handle h) (Historical.validate h x budget) (.error .closed)
  | validateHybrid (h : Handle) (x : Submission) (receipts : List Receipt) (budget : Nat) :
      SpentProbe (.handle h) (Historical.validateHybrid h x receipts budget) (.error .closed)
  | nominate (h : Handle) : SpentProbe (.handle h) (Historical.nominate h) (.error .closed)
  | install (h : Handle) (ticket : Ticket) (budget : Option Nat) :
      SpentProbe (.handle h) (Historical.install h ticket budget) (.error .closed)
  | rewind (h : Handle) (target : Retained) : SpentProbe (.handle h) (Historical.rewind h target) (.error .closed)
  | configure (h : Handle) (limits : Limits) : SpentProbe (.handle h) (Historical.configure h limits) (.error .closed)
  | checkpoint (h : Handle) : SpentProbe (.handle h) (Historical.checkpoint h) (.error .closed)
  | openCut (cut : CheckedCut) : SpentProbe (.cut cut) (Historical.openCut cut) (.error .closed)
  | closeHandle (h : Handle) : SpentProbe (.handle h) (Historical.close h) (.ok ())
  | closeCut (cut : CheckedCut) : SpentProbe (.cut cut) (CheckedCut.close cut) (.ok ())

private theorem dispose_transferred {memory : Memory} {m : Std.Mutex (Option RawLive)} {s}
    (spent : memory.cell m none s) (frame : EmptyFrame memory m s) :
    At ((historical% dispose) m) s (fun out t => out = .ok () ∧ memory.unchanged s t) := by
  unfoldHistorical dispose
  apply emptyFrame_at spent frame
  intro v u read
  have readIO : ((mutexRef m).get : IO (Option RawLive)) v = .ok none u := lifted read
  simp only [atomicBind, atomicGet, bindIO, EST.bind, readIO, atomicPure, pureIO]

theorem SpentProbe.run {memory : Memory} {inventory capability α} {command : IO (Except Error α)} {answer s}
    (probe : SpentProbe capability command answer) (laws : memory.FrameLaws)
    (held : SpentInventory.Holds inventory memory s) (member : capability ∈ inventory) :
    At command s (fun out t => out = answer ∧ memory.unchanged s t) := by
  cases probe with
  | checkpoint h =>
    have spent := held.handle member
    unfold Historical.checkpoint
    apply emptyFrame_at spent (spent.frameService laws)
    intro v u read
    have readIO : ((mutexRef (handleCell h)).get : IO (Option RawLive)) v = .ok none u := lifted read
    simp only [atomicBind, atomicGet, bindIO, EST.bind, readIO, atomicPure, pureIO]
  | openCut c =>
    have spent := held.cut member
    exact openCut_transferred spent (spent.frameService laws)
  | closeHandle h =>
    have spent := held.handle member
    exact dispose_transferred spent (spent.frameService laws)
  | closeCut c =>
    have spent := held.cut member
    exact dispose_transferred spent (spent.frameService laws)
  | _ =>
    have spent := held.handle member
    exact withLive_transferred spent (spent.frameService laws) _

theorem LiveAt.frame {memory sdk root h i s t} (before : LiveAt memory sdk root h i s)
    (same : memory.unchanged s t) : LiveAt memory sdk root h i t := by
  obtain ⟨l,cell,selected⟩ := before.storage
  exact (sessionPrivate% LiveAt.mk) ⟨l,memory.cell_of same cell,selected⟩ before.selection before.registry

theorem CutAt.frame {memory sdk root cut i s t} (before : CutAt memory sdk root cut i s)
    (same : memory.unchanged s t) : CutAt memory sdk root cut i t := by
  obtain ⟨l,cell,selected⟩ := before.storage
  exact (sessionPrivate% CutAt.mk) ⟨l,memory.cell_of same cell,selected⟩ before.selection before.registry before.noTicket

private def EmptyRelease (memory : Memory) (m : Std.Mutex (Option RawLive)) (s : World) : Prop :=
  ∀ t u, m.mutex.lock s = .mk () t →
    ((mutexRef m).get : BaseIO (Option RawLive)) t = .mk none u →
    ∃ v, m.mutex.unlock u = .mk () v ∧ memory.cell m none v

/-- No-write unlock of a handle whose reached read returned no owner. -/
def HandleRelease (memory : Memory) (h : Handle) (s : World) : Prop := EmptyRelease memory (handleCell h) s

/-- No-write unlock of a cut whose reached read returned no owner. -/
def CutRelease (memory : Memory) (cut : CheckedCut) (s : World) : Prop := EmptyRelease memory (cutCell cut) s

private theorem emptyAtomic_at {memory : Memory} {m : Std.Mutex (Option RawLive)} {s}
    {act : Std.AtomicT (Option RawLive) IO α} {answer : α}
    (spent : memory.cell m none s) (release : EmptyRelease memory m s)
    (body : ∀ v u, ((mutexRef m).get : BaseIO (Option RawLive)) v = .mk none u →
      act (mutexRef m) v = .ok answer u) :
    At (m.atomically act) s (fun out t => out = answer ∧ memory.cell m none t) := by
  obtain ⟨v,u,lock,read,_,_⟩ := memory.enter spent
  obtain ⟨t,unlock,empty⟩ := release v u lock read
  refine ⟨answer,t,?_,rfl,empty⟩
  rw [mutexAtomic]
  apply finallyIO _ (lifted unlock)
  simp only [bindIO, EST.bind, lifted lock, body v u read]

private theorem withLive_spent {memory h s α}
    (spent : HandleSpent memory h s) (release : HandleRelease memory h s)
    (action : RawLive → SelectionProbe.Session → IO (RawLive × Except Error α)) :
    At ((historical% withLive) h action) s (fun out t => out = .error .closed ∧ HandleSpent memory h t) := by
  unfoldHistorical withLive
  apply emptyAtomic_at spent release
  intro v u read
  have readIO : ((mutexRef (handleCell h)).get : IO (Option RawLive)) v = .ok none u := lifted read
  simp only [atomicBind, atomicGet, bindIO, EST.bind, readIO, atomicPure, pureIO]

theorem observe_spent {memory h s} (spent : HandleSpent memory h s) (release : HandleRelease memory h s) :
    At (observe h) s (fun out t => out = .error .closed ∧ HandleSpent memory h t) :=
  withLive_spent spent release _

theorem current_spent {memory h s} (spent : HandleSpent memory h s) (release : HandleRelease memory h s) :
    At (current h) s (fun out t => out = .error .closed ∧ HandleSpent memory h t) :=
  withLive_spent spent release _

theorem retained_spent {memory h s} (spent : HandleSpent memory h s) (release : HandleRelease memory h s)
    (rank : Nat) : At (retained h rank) s (fun out t => out = .error .closed ∧ HandleSpent memory h t) :=
  withLive_spent spent release _

theorem receive_spent {memory h s} (spent : HandleSpent memory h s) (release : HandleRelease memory h s)
    (parent : Retained) (input : Input) :
    At (receive h parent input) s (fun out t => out = .error .closed ∧ HandleSpent memory h t) :=
  withLive_spent spent release _

theorem residual_spent {memory h s} (spent : HandleSpent memory h s) (release : HandleRelease memory h s)
    (x : Submission) : At (residual h x) s (fun out t => out = .error .closed ∧ HandleSpent memory h t) :=
  withLive_spent spent release _

theorem validate_spent {memory h s} (spent : HandleSpent memory h s) (release : HandleRelease memory h s)
    (x : Submission) (budget : Nat := 1) :
    At (validate h x budget) s (fun out t => out = .error .closed ∧ HandleSpent memory h t) :=
  withLive_spent spent release _

theorem validateHybrid_spent {memory h s} (spent : HandleSpent memory h s) (release : HandleRelease memory h s)
    (x : Submission) (receipts : List Receipt) (budget : Nat := 1) :
    At (validateHybrid h x receipts budget) s (fun out t => out = .error .closed ∧ HandleSpent memory h t) :=
  withLive_spent spent release _

theorem nominate_spent {memory h s} (spent : HandleSpent memory h s) (release : HandleRelease memory h s) :
    At (nominate h) s (fun out t => out = .error .closed ∧ HandleSpent memory h t) :=
  withLive_spent spent release _

theorem install_spent {memory h s} (spent : HandleSpent memory h s) (release : HandleRelease memory h s)
    (ticket : Ticket) (budget : Option Nat := none) :
    At (install h ticket budget) s (fun out t => out = .error .closed ∧ HandleSpent memory h t) :=
  withLive_spent spent release _

theorem rewind_spent {memory h s} (spent : HandleSpent memory h s) (release : HandleRelease memory h s)
    (target : Retained) : At (rewind h target) s (fun out t => out = .error .closed ∧ HandleSpent memory h t) :=
  withLive_spent spent release _

theorem configure_spent {memory h s} (spent : HandleSpent memory h s) (release : HandleRelease memory h s)
    (limits : Limits) : At (configure h limits) s (fun out t => out = .error .closed ∧ HandleSpent memory h t) :=
  withLive_spent spent release _

theorem checkpoint_spent {memory h s} (spent : HandleSpent memory h s) (release : HandleRelease memory h s) :
    At (checkpoint h) s (fun out t => out = .error .closed ∧ HandleSpent memory h t) := by
  unfold checkpoint
  apply emptyAtomic_at spent release
  intro v u read
  have readIO : ((mutexRef (handleCell h)).get : IO (Option RawLive)) v = .ok none u := lifted read
  simp only [atomicBind, atomicGet, bindIO, EST.bind, readIO, atomicPure, pureIO]

theorem openCut_spent_at {memory cut s} (spent : CutSpent memory cut s) (release : CutRelease memory cut s) :
    At (openCut cut) s (fun out t => out = .error .closed ∧ CutSpent memory cut t) := by
  unfold openCut
  apply emptyAtomic_at spent release
  intro v u read
  have readIO : ((mutexRef (cutCell cut)).get : IO (Option RawLive)) v = .ok none u := lifted read
  simp only [atomicBind, atomicGet, bindIO, EST.bind, readIO, atomicPure, pureIO]

private theorem dispose_spent {memory : Memory} {m : Std.Mutex (Option RawLive)} {s}
    (spent : memory.cell m none s) (release : EmptyRelease memory m s) :
    At ((historical% dispose) m) s (fun out t => out = .ok () ∧ memory.cell m none t) := by
  unfoldHistorical dispose
  apply emptyAtomic_at spent release
  intro v u read
  have readIO : ((mutexRef m).get : IO (Option RawLive)) v = .ok none u := lifted read
  simp only [atomicBind, atomicGet, bindIO, EST.bind, readIO, atomicPure, pureIO]

theorem close_spent {memory h s} (spent : HandleSpent memory h s) (release : HandleRelease memory h s) :
    At (close h) s (fun out t => out = .ok () ∧ HandleSpent memory h t) :=
  dispose_spent spent release

theorem close_cut_spent {memory cut s} (spent : CutSpent memory cut s) (release : CutRelease memory cut s) :
    At (CheckedCut.close cut) s (fun out t => out = .ok () ∧ CutSpent memory cut t) :=
  dispose_spent spent release

/-- All three provider stops are attempted under the lock after detachment.
A later `finally` failure takes priority over an earlier failure. -/
structure CloseStops where
  note : Except IO.Error Unit
  sapling : Except IO.Error Unit
  history : Except IO.Error Unit

private def afterFinally (prior next : Except IO.Error Unit) : Except IO.Error Unit :=
  match next with
  | .ok _ => prior
  | .error e => .error e

/-- The selected error is a cleanup diagnostic, never a validity verdict. -/
def CloseStops.report (result : CloseStops) : Except Error Unit :=
  match afterFinally (afterFinally result.note result.sapling) result.history with
  | .ok u => .ok u
  | .error e => .error (.operational .io e.toString)

def ClosedWith (result : CloseStops) (out : Except Error Unit) : Prop := out = result.report

private def stopOut (result : Except IO.Error Unit) (t : World) : EST.Out IO.Error IO.RealWorld Unit :=
  match result with
  | .ok a => .ok a t
  | .error e => .error e t

/-- The leaf provider stops, at consecutive reached worlds. For example,
the note stop may raise an IO error and the sapling/history stops still run. -/
def CloseStops.Reached (result : CloseStops) (p : Providers) (s t : World) : Prop :=
  ∃ u v, p.note.stop s = stopOut result.note u ∧
    p.sapling.stop u = stopOut result.sapling v ∧ p.history.stop v = stopOut result.history t

private def DisposeHost (memory : Memory) (m : Std.Mutex (Option RawLive)) (p : Providers)
    (s : World) (outcome : CloseStops → Prop) : Prop :=
  ∀ live v u, RawLive.provider live = p → m.mutex.lock s = .mk () v →
    ((mutexRef m).get : BaseIO (Option RawLive)) v = .mk (some live) u →
    ∃ (a d t : World) (result : CloseStops),
      ((mutexRef m).set none : BaseIO Unit) u = .mk () a ∧ result.Reached p a d ∧
      m.mutex.unlock d = .mk () t ∧ memory.cell m none t ∧ outcome result

/-- Refine the reported cleanup by a property of the primitive provider stops. -/
def HandleCloseHost.With (memory : Memory) (h : Handle) (i : Index)
    (s : World) (outcome : CloseStops → Prop) : Prop :=
  DisposeHost memory (handleCell h) i.provider s outcome

/-- Refine the reported cleanup by a property of the primitive provider stops. -/
def CutCloseHost.With (memory : Memory) (cut : CheckedCut) (i : Index)
    (s : World) (outcome : CloseStops → Prop) : Prop :=
  DisposeHost memory (cutCell cut) i.provider s outcome

/-- Reached primitive set, stop and unlock service. Each stop can report an
IO error; termination/allocation failure outside this model is not covered. -/
def HandleCloseHost (memory : Memory) (h : Handle) (i : Index) (s : World) : Prop :=
  HandleCloseHost.With memory h i s (fun _ => True)

/-- The same primitive close service for the cut that currently owns the providers. -/
def CutCloseHost (memory : Memory) (cut : CheckedCut) (i : Index) (s : World) : Prop :=
  CutCloseHost.With memory cut i s (fun _ => True)

private theorem stopFinally_at {act finish : IO Unit} {s t u first second}
    (ran : act s = stopOut first t) (cleanup : finish t = stopOut second u) :
    (try act finally finish) s = stopOut (afterFinally first second) u := by
  change (EST.bind (MonadFinally.tryFinally' act (fun _ => finish)) _) s = _
  cases first <;> cases second <;> simp [EST.bind, MonadFinally.tryFinally', ran, cleanup,
    EST.pure, stopOut, afterFinally]

private theorem dispose_at {memory : Memory} {m : Std.Mutex (Option RawLive)} {live i s outcome}
    (cell : memory.cell m (some live) s) (selected : SelectedAt i live)
    (host : DisposeHost memory m i.provider s outcome) :
    At ((historical% dispose) m) s (fun out t => ∃ result, ClosedWith result out ∧
      memory.cell m none t ∧ outcome result) := by
  obtain ⟨v,u,locked,read,_,_⟩ := memory.enter cell
  have provider : RawLive.provider live = i.provider := (congrArg Index.provider selected.1).symm
  obtain ⟨a,d,t,result,clear,⟨b,c,note,sapling,history⟩,unlock,spent,why⟩ := host live v u provider locked read
  rw [← provider] at note sapling history
  refine ⟨result.report,t,?_,result,rfl,spent,why⟩
  unfoldHistorical dispose
  rw [mutexAtomic]
  apply finallyIO _ (lifted unlock)
  have readIO : ((mutexRef m).get : IO (Option RawLive)) v = .ok (some live) u := lifted read
  have clearIO : ((mutexRef m).set none : IO Unit) u = .ok () a := lifted clear
  change ((liftM m.mutex.lock : IO Unit) >>= _) s = _
  simp only [bindIO, EST.bind, lifted locked, atomicBind, atomicGet, readIO, atomicSet, clearIO]
  let stop := (try (try (RawLive.provider live).note.stop finally (RawLive.provider live).sapling.stop)
    finally (RawLive.provider live).history.stop)
  have stopped : stop a = stopOut (afterFinally (afterFinally result.note result.sapling) result.history) d :=
    stopFinally_at (stopFinally_at note sapling) history
  change EST.bind (EST.tryCatch (EST.bind stop (fun _ => pure
      (.error (.ok ()) : Except (Except Error Unit) (Except Error Unit))))
      (fun e => pure (.error (.error (.operational .io e.toString)))))
    (fun ret => (EarlyReturn.runK ret pure pure : Std.AtomicT (Option RawLive) IO (Except Error Unit))
      (mutexRef m)) a = EST.Out.ok result.report d
  unfold CloseStops.report
  generalize eq : afterFinally (afterFinally result.note result.sapling) result.history = joined at stopped ⊢
  cases joined with
  | ok value =>
    cases value
    simp only [EST.tryCatch, EST.bind, stopped, stopOut]
    rfl
  | error err =>
    simp only [EST.tryCatch, EST.bind, stopped, stopOut]
    rfl

theorem close_live_of {memory sdk root h i s outcome} (liveAt : LiveAt memory sdk root h i s)
    (host : HandleCloseHost.With memory h i s outcome) :
    At (close h) s (fun out t => ∃ result, ClosedWith result out ∧ HandleSpent memory h t ∧ outcome result) := by
  obtain ⟨_,cell,selected⟩ := liveAt.storage
  exact dispose_at cell selected host

theorem close_cut_of {memory sdk root cut i s outcome} (checked : CutAt memory sdk root cut i s)
    (host : CutCloseHost.With memory cut i s outcome) :
    At (CheckedCut.close cut) s (fun out t => ∃ result, ClosedWith result out ∧ CutSpent memory cut t ∧ outcome result) := by
  obtain ⟨_,cell,selected⟩ := checked.storage
  exact dispose_at cell selected host

/-- Detachment is permanent on both successful and failed modeled cleanup. -/
theorem close_live {memory sdk root h i s} (liveAt : LiveAt memory sdk root h i s)
    (host : HandleCloseHost memory h i s) :
    At (close h) s (fun out t => ∃ result, ClosedWith result out ∧ HandleSpent memory h t) :=
  (close_live_of liveAt host).weaken fun _ _ ⟨result,returned,spent,_⟩ => ⟨result,returned,spent⟩

/-- Closing an unopened checked cut consumes the owner even when a stop fails. -/
theorem close_cut {memory sdk root cut i s} (checked : CutAt memory sdk root cut i s)
    (host : CutCloseHost memory cut i s) :
    At (CheckedCut.close cut) s (fun out t => ∃ result, ClosedWith result out ∧ CutSpent memory cut t) :=
  (close_cut_of checked host).weaken fun _ _ ⟨result,returned,spent,_⟩ => ⟨result,returned,spent⟩

/-- A provider stop may fail, but cleanup must preserve the frame and the
closed handle becomes another spent capability in that frame. -/
theorem close_live_framed {memory sdk root h i s inventory} {laws : memory.FrameLaws}
    (liveAt : LiveAt memory sdk root h i s) (inventoryAt : SpentInventory.Holds inventory memory s)
    (host : HandleCloseHost (inventory.scope memory laws) h i s) :
    At (close h) s (fun out t => ∃ result, ClosedWith result out ∧
      SpentInventory.Holds (.handle h :: inventory) memory t) :=
  (close_live (liveAt.inInventory inventoryAt) host).weaken
    fun _ _ ⟨result,closed,spent⟩ => ⟨result,closed,SpentInventory.Holds.pushHandle spent.2.1 spent.1⟩

theorem close_cut_framed {memory sdk root cut i s inventory} {laws : memory.FrameLaws}
    (checked : CutAt memory sdk root cut i s) (inventoryAt : SpentInventory.Holds inventory memory s)
    (host : CutCloseHost (inventory.scope memory laws) cut i s) :
    At (CheckedCut.close cut) s (fun out t => ∃ result, ClosedWith result out ∧
      SpentInventory.Holds (.cut cut :: inventory) memory t) :=
  (close_cut (checked.inInventory inventoryAt) host).weaken
    fun _ _ ⟨result,closed,spent⟩ => ⟨result,closed,SpentInventory.Holds.pushCut spent.2.1 spent.1⟩

end Zcash.Validator.Historical.Proofs
