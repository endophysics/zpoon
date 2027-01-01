import Zcash.Validator.Historical.FacadeTransport
import Zcash.Runtime.Historical.LocalSourceStartupOpening
import Zcash.Runtime.Historical.LocalSource
import Zcash.Runtime.Historical.LocalHistoryReadback
import Zcash.Runtime.Historical.TypedSelectionProofs

namespace Zcash.Validator.Historical.Proofs

open Zcash.Chain.Historical Zcash.Chain.Historical.Branch
open Zcash.Runtime Zcash.Runtime.Historical Zcash.Runtime.Historical.BranchProbe
open Zcash.Validation.Historical Zcash.Validation.Historical.Ironwood
open WorkerReplay WorkerPublication WorkerAttempt WorkerAuthorization WorkerDocument
open Zcash.Runtime.Report
open Zcash.Runtime.ReportRefinement (fragmentBytes)
local macro "historical%" n:ident : term =>
  return Lean.mkIdent ((Lean.Name.num `_private.Zcash.Validator.Historical 0) ++
    `Zcash.Validator.Historical ++ n.getId.eraseMacroScopes)
local macro "unfoldHistorical " n:ident : tactic => do
  let id := Lean.mkIdent ((Lean.Name.num `_private.Zcash.Validator.Historical 0) ++
    `Zcash.Validator.Historical ++ n.getId.eraseMacroScopes)
  `(tactic| unfold $id:ident)
local notation "handleCell" => (historical% Handle.cell)
local notation "handleKey" => (historical% Handle.key)
local notation "cutCell" => (historical% CheckedCut.cell)
local macro "mutexRef" : term => return Lean.mkIdent ((Lean.Name.num `_private.Zcash.Validator.Historical.Physical 0) ++
  `Zcash.Validator.Historical.Proofs.mutexRef)

abbrev Deployment := JoinSplitPlan.Ed25519Deployment
abbrev Valid := BranchProbe.LocalSource.Allowed
abbrev Opening := RawLocalOpening.Source
abbrev Parameters := RawLocalOpening.KeySource
abbrev StartHost := RawLocalOpening.ReferenceHost

/-- The sealed commands carry retained source evidence on all checked paths,
not just the latest selection or the last installed path. -/
abbrev Evidence (p : Providers) (e : Edge) : Prop :=
  LocalHistory.Observed WorkerLocalExecution.interpretations p e

structure CheckedPath (sdk : Deployment) (p : Providers) (root : State) (path : Path) : Prop where
  source : LocalHistory.SourceSpine (Valid sdk) root path
  observed : ∀ e ∈ path.records, Evidence p e

theorem CheckedPath.invariant {sdk p root path} (checked : CheckedPath sdk p root path)
    (initial : StateInvariant root) : StateInvariant path.state :=
  LocalHistory.invariant_of_suffix checked.source.records initial
    (fun e mem => (checked.observed e (List.mem_reverse.mp mem)).1)

theorem CheckedPath.work {sdk p root path} (checked : CheckedPath sdk p root path)
    (rootWork : Selection.GenesisWork root root.chainWork) : Selection.SourceTotal path path.state.chainWork :=
  checked.source.work rootWork (fun e mem => (checked.observed e mem).1)

/-- Values at the checked indices, prior to reopening or moving the lock's
ownership. Clients receive these indices from the completeness theorems. -/
structure Index where
  private mk ::
  provider : Providers
  run : SelectionProbe.Session
  rank : Nat
  invocation : Nat
  nomination : Nat

abbrev Index.book (i : Index) := i.run.book
abbrev Index.state (i : Index) := i.book.current.active.state
abbrev Index.generation (i : Index) := i.book.current.generation
abbrev Index.revision (i : Index) := i.book.revision

def Index.fresh (i : Index) (rank : Nat) (input : Input) : Prop :=
  ∀ entry ∈ i.book.notices, entry.2.key ≠ (rank, input.raw)

structure Registry (sdk : Deployment) (root : State) (i : Index) : Prop where
  invariant : StateInvariant root
  work : Selection.GenesisWork root root.chainWork
  active : CheckedPath sdk i.provider root i.book.current.active
  tips : ∀ t ∈ i.book.tips, CheckedPath sdk i.provider root t.path
  bounded : ∀ t ∈ i.book.tips, t.rank ≤ i.book.notices.length
  unique : ∀ a ∈ i.book.tips, ∀ b ∈ i.book.tips, a.rank = b.rank → a = b

def indexOf (live : RawLive) (run : SelectionProbe.Session) : Index :=
  ⟨live.provider,run,live.rank,live.invocation,live.nomination⟩

def SelectedAt (i : Index) (live : RawLive) : Prop :=
  i = indexOf live i.run ∧ live.actor.selection = some i.run ∧
  live.actor.controller = i.book.current ∧ live.sink = none

/-- The live handle contains exactly the indexed actor, selected providers
and retained source evidence. Constructors are private to the bridge. -/
structure LiveAt (memory : Memory) (sdk : Deployment) (root : State)
    (h : Handle) (i : Index) (s : World) : Prop where
  private mk ::
  storage : ∃ live, memory.cell (handleCell h) (some live) s ∧ SelectedAt i live
  selection : Nonempty (BranchProbe.LocalSource.StartupSelection sdk i.provider)
  registry : Registry sdk root i

/-- A rank lookup belongs to this handle and the represented checked
occurrence; it cannot be reused under a different owner. -/
structure RetainedAt (h : Handle) (i : Index) (value : Retained) (path : Path) : Prop where
  private mk ::
  key : (historical% Retained.key) value = handleKey h
  hit : Selection.findTip i.book value.rank = some ⟨value.rank,path⟩
  child : value.state = path.state
  source : value.source = path.records.head?.map (·.source)
  parent : value.parent = (i.book.notices.lookup value.rank).map (·.parent)

/-- The actual public submission at exactly the generation and revision
at which its immutable notice was registered. -/
structure ReceivedAt (h : Handle) (i : Index) (value : Submission) (path : Path) : Prop where
  private mk ::
  key : (historical% Submission.key) value = handleKey h
  generation : (historical% Submission.generation) value = i.generation
  revision : (historical% Submission.revision) value = i.revision
  registered : i.book.notices.lookup value.rank = some ⟨value.parent,value.source⟩
  pending : Selection.findTip i.book value.rank = none
  parent : Selection.findTip i.book value.parent = some ⟨value.parent,path⟩
  position : value.rank ≤ i.book.notices.length
  clock : value.source.receivedAt < 2 ^ 64

/-- Native file service after the genuine sealed command's return. This is
only cleanup and the already acquired lock, not a demanded worker result. -/
def Finalize (memory : Memory) (h : Handle) (i : Index) (command : SelectionProbe.Command) : Prop :=
  ∀ s spool failed context t, memory.held (handleCell h).mutex s →
    Started s i.provider i.invocation [i.generation,i.revision] command spool failed context t →
    ∀ result u, TypedSelection.runSealed i.provider context spool failed i.run command t = .ok result u →
      SpoolClose memory spool u ∧ memory.held (handleCell h).mutex u

/-- Capacity and physical append at the initial cursor of a command with
no attempts. The required bytes are measured from its deterministic row. -/
def DecisionStorage (memory : Memory) (h : Handle) (i : Index) (command : SelectionProbe.Command)
    (step : SelectionProbe.Transition) : Prop :=
  ∀ s spool failed context t, memory.held (handleCell h).mutex s →
    Started s i.provider i.invocation [i.generation,i.revision] command spool failed context t →
    let outcome := historicalOutcome context.invocation context.owner context.operation
    let trace := SelectionDecisionTrace.canonical i.book.current outcome step
    ∃ capacity cursor, RowPrimitives spool failed capacity t 0 (fragmentBytes trace.fragments) cursor

theorem findTip_member {b rank t} (found : Selection.findTip b rank = some t) :
    t ∈ b.tips := List.mem_of_find?_eq_some found

theorem findTip_rank {b rank t} (found : Selection.findTip b rank = some t) : t.rank = rank := by
  have p := List.find?_some found
  exact Nat.beq_eq.mp p

private theorem emptyRegistry {sdk p root limits} (valid : StateInvariant root)
    (work : Selection.GenesisWork root root.chainWork) :
    Registry sdk root ⟨p,⟨Selection.start ⟨⟨root,[]⟩,0⟩ limits,none⟩,0,1,0⟩ := by
  let path : Path := ⟨root,[]⟩
  have empty : CheckedPath sdk p root path := ⟨⟨.here,by simp [path]⟩,by simp [path]⟩
  refine ⟨valid,work,empty,?_,?_,?_⟩
  · intro t h
    have eq : t = (⟨0,path⟩ : Selection.Tip) := List.mem_singleton.mp h
    exact eq ▸ empty
  · intro t h
    have eq : t = (⟨0,path⟩ : Selection.Tip) := List.mem_singleton.mp h
    exact eq ▸ Nat.le_refl 0
  · intro a ha b hb _
    exact (List.mem_singleton.mp ha).trans (List.mem_singleton.mp hb).symm

/-- Independent configured genesis and the selected embedded key artifacts
produce the actual public handle. The witness stores the original checked
state and the exact opening profile, not a separately opened worker. -/
theorem openGenesis_complete {memory : Memory} {sdk cfg raw s}
    (source : Opening sdk cfg.profile raw) (execution : cfg.execution = .local sdk) (quiet : cfg.sink = none)
    (keys : Parameters) (refs : StartHost) (physical : refs.live 9 s)
    (allocation : ∀ p root t, RawLocalOpening.Opened refs keys sdk cfg.profile raw p root t → memory.available t) :
    At (openGenesis cfg raw) s (fun out t => ∃ h i root,
      out = .ok h ∧ i.state = root ∧ i.rank = 0 ∧ i.generation = 0 ∧
      LocalHeader.GenesisSource cfg.profile raw root ∧ GenesisDerived cfg.profile root ∧
      Selection.findTip i.book 0 = some ⟨0,⟨root,[]⟩⟩ ∧ (∀ input, i.fresh 0 input) ∧
      LiveAt memory sdk root h i t) := by
  obtain ⟨p,root,u,opened,capability⟩ := RawLocalOpening.startLocal_complete source keys refs physical
  let c : Controller := ⟨⟨root,[]⟩,0⟩
  let run : SelectionProbe.Session := ⟨Selection.start c cfg.limits,none⟩
  let actor : Actor := {controller := c, selection := some run}
  let live := RawLive.mk p actor 0 1 0 cfg.sink none
  obtain ⟨h,t,new,stored,_,_⟩ := newHandle_at (allocation p root u capability) live
  refine ⟨.ok h,t,?_,h,indexOf live run,root,rfl,rfl,rfl,rfl,capability.genesis,capability.derived,
    rfl,(fun _ _ impossible => False.elim (List.not_mem_nil impossible)),
    ⟨⟨live,stored,rfl,rfl,rfl,quiet⟩,⟨BranchProbe.LocalSource.StartupSelection.ofCapability capability.toCapability⟩,
      emptyRegistry capability.invariant capability.work⟩⟩
  have started : (liftM (BranchProbe.startLocal LocalDecision.check (.local sdk) cfg.profile raw).toBaseIO :
      IO (Except IO.Error (Except LocalStartupError (Providers × Controller)))) s = .ok (.ok (.ok (p,c))) u := by
    apply lifted
    unfold EIO.toBaseIO
    rw [opened]
  unfold openGenesis
  simp only [Nat.not_lt_of_ge source.genesis.size, ↓reduceIte, execution, bindIO, EST.bind, started]
  change (match (historical% newHandle) live u with
    | .ok a w => (pure (.ok a) : IO (Except Error Handle)) w
    | .error e w => EST.Out.error e w) = _
  simp only [new, pureIO]

/-- Re-acquire a retained parent from its checked rank. The returned parent
uses this handle's owner token, including on a reopened checked cut. -/
theorem retained_complete {memory sdk root h i s} {rank : Nat} {path : Path}
    (current : LiveAt memory sdk root h i s)
    (represented : Selection.findTip i.book rank = some ⟨rank,path⟩) :
    At (retained h rank) s (fun out t => ∃ value,
      out = .ok value ∧ value.rank = rank ∧ RetainedAt h i value path ∧ LiveAt memory sdk root h i t) := by
  obtain ⟨live,cell,coordinates,session,controller,quiet⟩ := current.storage
  unfold retained
  apply (withLive_at cell session ?_).weaken
  · intro out t h'
    obtain ⟨_,_,cert⟩ := h'
    exact cert
  intro u locked ready
  let value := (historical% Retained.mk) (handleKey h) rank path.state (path.records.head?.map (·.source))
    ((i.book.notices.lookup rank).map (·.parent))
  have exactValue : (historical% atRank) h i.book rank = .ok value := by
    unfoldHistorical atRank
    simp [represented, pure, Except.pure, value]
  rw [exactValue]
  exact At.pure ⟨locked,fun _ stored _ => ⟨value,rfl,rfl,⟨rfl,represented,rfl,rfl,rfl⟩,
    ⟨⟨live,stored,coordinates,session,controller,quiet⟩,current.selection,current.registry⟩⟩⟩

theorem finishCoordinates {i live command context step next}
    (old : SelectedAt i live) (after : step.next = some next) :
    SelectedAt (indexOf (finishCommand live command context step) next)
      (finishCommand live command context step) := by
  refine ⟨rfl,?_,?_,old.2.2.2⟩
  all_goals
    dsimp only [indexOf, finishCommand, RawLive.actor]
    unfold Actor.installed
    split <;> simp [Actor.afterSelection, selectedInstall, after]

theorem finishIndex_provider {live command ctx step next} :
    (indexOf (finishCommand live command ctx step) next).provider = live.provider := rfl

-- A no-attempt command needs at most one final decision append. Both the
-- branch and its row are derived here; neither return is a host premise.
private theorem seal_decision {memory h i command step s}
    (host : DecisionStorage memory h i command step)
    {spool failed ctx t}
    (held : memory.held (handleCell h).mutex s)
    (started : Started s i.provider i.invocation [i.generation,i.revision] command spool failed ctx t)
    (execute : TypedSelection.execute i.provider ctx spool failed i.run command t = .ok step t)
    (required : ∃ row, selectionEvidence i.book.current (some i.run) ctx.operation
      (historicalOutcome ctx.invocation ctx.owner ctx.operation) step = some row) :
    ∃ u, TypedSelection.runSealed i.provider ctx spool failed i.run command t = .ok (step,true) u := by
  let o := historicalOutcome ctx.invocation ctx.owner ctx.operation
  obtain ⟨_,recorded⟩ := required
  obtain ⟨_,_,space⟩ := host s spool failed ctx t held started
  let trace := SelectionDecisionTrace.canonical i.book.current o step
  obtain ⟨u,stored⟩ := space.record (fun w _ => selectionEvidence_append (trace := trace) recorded w)
  exact ⟨u,sealSelected_at execute recorded stored⟩

private def receiveBook (i : Index) (rank : Nat) (input : Input) : Selection.Book :=
  {i.book with
    revision := i.revision + 1
    notices := (i.book.notices.length + 1, ⟨rank,input⟩) :: i.book.notices}

def receiveDecision (i : Index) (rank : Nat) (input : Input) : SelectionProbe.Transition :=
  ⟨some {i.run with book := receiveBook i rank input}, .pending, some (i.book.notices.length + 1), 0,false,none⟩

private theorem lookupAbsent {b rank} (below : ∀ t ∈ b.tips, t.rank < rank) :
    Selection.findTip b rank = none := by
  cases h : Selection.findTip b rank with
  | none => rfl
  | some tip =>
    exact False.elim ((Nat.ne_of_lt (below tip (findTip_member h))) (findTip_rank h))

private theorem frameOfSource {sdk parent input child} (edge : Valid sdk parent input child) :
    input.raw.size ≤ Zcash.Types.maxBlockBytes ∧
    ∃ view, Zcash.Block.Supported.decodeExact (BranchProbe.LocalSource.cursor input) = .ok view := by
  obtain ⟨scope,_,_,proof⟩ := edge
  obtain ⟨plan,_,wire,_,_,_⟩ := proof.preparation.original.commitments.projection
  exact ⟨proof.preparation.rawSize,plan.view,(Zcash.Block.Supported.decodeExact_view_iff _ _).mpr wire⟩

private theorem receiveExec {i : Index} {rank input} (fresh : i.fresh rank input) (bounded : rank ≤ i.book.notices.length)
    {view} (decoded : Zcash.Block.Supported.decodeExact (BranchProbe.LocalSource.cursor input) = .ok view)
    (ctx : AttemptContext) (spool : Report.Attempts) (failed : IO.Ref Bool) (t : World) :
    TypedSelection.execute i.provider ctx spool failed i.run (.receive ⟨rank,input⟩ wireRefusal) t =
      .ok (receiveDecision i rank input) t := by
  have unseen : Selection.first i.book ⟨rank,input⟩ = none := by
    unfold Selection.first
    cases h : i.book.notices.find? (fun item => decide (item.2.key = (⟨rank,input⟩ : Selection.Notice).key)) with
    | none => rfl
    | some row =>
      have hit := List.find?_some h
      exact False.elim (fresh row (List.mem_of_find?_eq_some h) (of_decide_eq_true hit))
  have read : Selection.receiveWith wireRefusal i.book ⟨rank,input⟩ =
      .ok (receiveBook i rank input,i.book.notices.length+1) := by
    change Zcash.Block.Supported.decodeExact ⟨input.raw,0,input.raw.size⟩ = _ at decoded
    simp [Selection.receiveWith, Nat.not_lt_of_ge bounded, decoded, Selection.register, unseen,
      receiveBook, pure, Except.pure]
  simp [TypedSelection.execute, SelectionProbe.perform, read, receiveDecision, receiveBook, Index.revision,pureIO]

/-- From a currently retained parent and a fresh original occurrence, the
actual `receive` returns the notice used by `validate_complete`. Framing
comes from the original source relation, not from an assumed decoder return. -/
theorem receive_complete {memory sdk root h i s parent path input child}
    (current : LiveAt memory sdk root h i s) (parentAt : RetainedAt h i parent path)
    (source : Valid sdk path.state input child) (clock : input.receivedAt < 2 ^ 64)
    (fresh : i.fresh parent.rank input)
    (storage : DecisionStorage memory h i (.receive ⟨parent.rank,input⟩ wireRefusal)
      (receiveDecision i parent.rank input))
    (finalize : Finalize memory h i (.receive ⟨parent.rank,input⟩ wireRefusal)) :
    At (receive h parent input) s (fun out t => ∃ submitted j,
      out = .ok submitted ∧ submitted.source = input ∧ submitted.parent = parent.rank ∧
      j.state = i.state ∧ LiveAt memory sdk root h j t ∧ ReceivedAt h j submitted path) := by
  obtain ⟨live,cell,coordinates,session,controller,quiet⟩ := current.storage
  obtain ⟨size,view,decode⟩ := frameOfSource source
  have below := current.registry.bounded _ (findTip_member parentAt.hit)
  let cmd : SelectionProbe.Command := .receive ⟨parent.rank,input⟩ wireRefusal
  let next : SelectionProbe.Session := {i.run with book := receiveBook i parent.rank input}
  let rank := i.book.notices.length+1
  let step := receiveDecision i parent.rank input
  let submitted := (historical% Submission.mk) (handleKey h) i.generation (i.revision+1) rank parent.rank input
  have provider : i.provider = RawLive.provider live := congrArg Index.provider coordinates
  have invocation : i.invocation = RawLive.invocation live := congrArg Index.invocation coordinates
  let post := fun (out : Except Error Submission) (t : World) => ∃ actual j,
    out = .ok actual ∧ actual.source = input ∧ actual.parent = parent.rank ∧
    j.state = i.state ∧ LiveAt memory sdk root h j t ∧ ReceivedAt h j actual path
  change At _ s post
  unfold receive
  refine (withLive_at (post := fun out _ t => post out t) cell session ?_).weaken ?_
  · intro u lock ready
    obtain ⟨v,key,transfer⟩ := memory.sameKey (handleKey h) ready
    have same : ((handleKey h).ptrEq ((historical% Retained.key) parent) : IO Bool) u = .ok true v := by
      rw [parentAt.key]
      exact lifted key
    apply bind_at same
    simp only [↓reduceIte, Nat.not_lt_of_ge size, Nat.not_le_of_lt clock]
    unfoldHistorical checked
    let meaning := fun (pair : RawLive × Except Error Submission) =>
      ∃ j, pair.2 = .ok submitted ∧ j.provider = i.provider ∧ SelectedAt j pair.1 ∧
        j.state = i.state ∧ Registry sdk root j ∧ ReceivedAt h j submitted path
    have did := perform_at (post := meaning) (memory.available_of transfer ready) (memory.held_of transfer lock)
      session controller quiet (command := cmd)
      (answer := fun _ selected step saved _ =>
        if saved then do
          match step.status with
          | .wrongContext => throw (.malformed "block framing")
          | .blocked => throw (.quota "block framing")
          | _ =>
            let some r := step.rank | throw (refusal step.status)
            return (historical% Submission.mk) (handleKey h) selected.book.current.generation selected.book.revision
              r parent.rank input
        else .error (.operational "mandatory spool"))
      (fun spool failed ctx t started => ?_)
    · refine did.weaken ?_
      rintro ⟨after,out⟩ _ ⟨held,j,ret,pEq,selected,unchanged,registry,received⟩
      exact ⟨held,fun _ stored _ => ⟨submitted,j,ret,rfl,rfl,unchanged,
        ⟨⟨after,stored,selected⟩,pEq.symm ▸ current.selection,registry⟩,received⟩⟩
    · have physical : Started v i.provider i.invocation [i.generation,i.revision] cmd spool failed ctx t := by
        simpa only [provider,invocation] using started
      have atLock := memory.held_of transfer lock
      have required : ∃ row, selectionEvidence i.book.current (some i.run) ctx.operation
          (historicalOutcome ctx.invocation ctx.owner ctx.operation) step = some row := by
        simp [selectionEvidence, step, receiveDecision, receiveBook, Index.revision, bne]
      obtain ⟨w,ran⟩ := seal_decision storage atLock physical
        (receiveExec fresh below decode ctx spool failed t) required
      obtain ⟨close,owns⟩ := finalize v spool failed ctx t atLock physical (step,true) w ran
      let after := finishCommand live cmd ctx step
      let j := indexOf after next
      have coords := finishCoordinates (command := cmd) (context := ctx)
        (show SelectedAt i live from ⟨coordinates,session,controller,quiet⟩)
        (show step.next = some next from rfl)
      have pEq : j.provider = i.provider := provider.symm
      refine ⟨(step,true),w,?_,rfl,close,owns,next,rfl,j,rfl,pEq,coords,rfl,?_,?_⟩
      · simpa only [provider] using ran
      · refine ⟨current.registry.invariant,current.registry.work,?_,?_,?_,?_⟩
        · change CheckedPath sdk j.provider root i.book.current.active
          rw [pEq]
          exact current.registry.active
        · intro tip mem
          rw [pEq]
          exact current.registry.tips tip mem
        · intro tip mem
          exact (current.registry.bounded tip mem).trans (Nat.le_succ _)
        · exact current.registry.unique
      · refine ⟨rfl,rfl,rfl,?_,?_,parentAt.hit,show rank ≤ rank from Nat.le_refl _,clock⟩
        · change List.lookup rank ((rank,⟨parent.rank,input⟩) :: i.book.notices) = _
          simp only [List.lookup_cons,beq_self_eq_true]
          rfl
        · exact lookupAbsent (fun tip mem => Nat.lt_succ_of_le (current.registry.bounded tip mem))
  · rintro _ _ ⟨_,_,cert⟩
    exact cert

/-- Snapshot of the same checked collection in the linear cut's mutex.
An outstanding nomination is deliberately absent. -/
structure CutAt (memory : Memory) (sdk : Deployment) (root : State)
    (cut : CheckedCut) (i : Index) (s : World) : Prop where
  private mk ::
  storage : ∃ live, memory.cell (cutCell cut) (some live) s ∧ SelectedAt i live
  selection : Nonempty (BranchProbe.LocalSource.StartupSelection sdk i.provider)
  registry : Registry sdk root i
  noTicket : i.run.saved = none

/-- The actual transfer clears the old handle's cell, preserving all the
represented ranks, exact old records and evidence in the checked cut. -/
theorem checkpoint_complete {memory sdk root h i s} (current : LiveAt memory sdk root h i s) :
    At (checkpoint h) s (fun out t => ∃ cut j,
      out = .ok cut ∧ j.book = i.book ∧ j.rank = i.rank ∧ j.provider = i.provider ∧
      CutAt memory sdk root cut j t) := by
  obtain ⟨live,cell,coordinates,session,controller,quiet⟩ := current.storage
  obtain ⟨u,v,lock,read,owns,ready⟩ := memory.enter cell
  let next : SelectionProbe.Session := ⟨i.book,none⟩
  let actor := {RawLive.actor live with selection := some next}
  let after := RawLive.mk (RawLive.provider live) actor (RawLive.rank live) (RawLive.invocation live)
    (RawLive.nomination live) (RawLive.sink live) (RawLive.last live)
  obtain ⟨m,w,created,stored,frame,fresh⟩ := Memory.new_at ready (some after)
  obtain ⟨x,t,clear,unlock,_,_,preserve⟩ := memory.leave (m := handleCell h)
    (memory.held_of frame owns) none
  let cut := (historical% CheckedCut.mk) m
  have kept : memory.cell (cutCell cut) (some after) t :=
    preserve (fresh (handleCell h).mutex owns) stored
  have pEq : RawLive.provider live = i.provider := (congrArg Index.provider coordinates).symm
  have rEq : RawLive.rank live = i.rank := (congrArg Index.rank coordinates).symm
  refine ⟨.ok cut,t,?_,cut,indexOf after next,rfl,rfl,rEq,pEq,
    ⟨⟨after,kept,rfl,rfl,controller,quiet⟩,?_,?_,rfl⟩⟩
  · unfold checkpoint
    rw [mutexAtomic]
    apply finallyIO _ (lifted unlock)
    have readIO : ((mutexRef (handleCell h)).get : IO (Option RawLive)) u = .ok (some live) v := lifted read
    have clearIO : ((mutexRef (handleCell h)).set none : IO Unit) w = .ok () x := lifted clear
    have opened : (liftM (Std.Mutex.new (some after)) : IO (Std.Mutex (Option RawLive))) v = .ok m w :=
      lifted created
    change ((liftM (handleCell h).mutex.lock : IO Unit) >>= _) s = _
    simp only [bindIO, EST.bind, lifted lock, atomicBind, atomicGet, readIO, session]
    have liftedOpen :
        (liftM (Std.Mutex.new (some after)) :
          Std.AtomicT (Option RawLive) IO (Std.Mutex (Option RawLive)))
          (mutexRef (handleCell h)) v = .ok m w := by
      change ((liftM (liftM (Std.Mutex.new (some after)) : IO (Std.Mutex (Option RawLive))) :
        Std.AtomicT (Option RawLive) IO (Std.Mutex (Option RawLive))) (mutexRef (handleCell h))) v = _
      rw [atomicLift]
      exact opened
    rw [show (Option.map (fun x : SelectionProbe.Session => {x with saved := none}) (some i.run)) = some next from rfl]
    rw [liftedOpen]
    simp only [atomicSet,clearIO,atomicPure,pureIO]
    rfl
  · simpa only [indexOf,show after.provider = RawLive.provider live from rfl,pEq] using current.selection
  · refine ⟨current.registry.invariant,current.registry.work,?_,?_,current.registry.bounded,current.registry.unique⟩
    · simpa only [indexOf,show after.provider = RawLive.provider live from rfl,pEq] using current.registry.active
    · intro tip mem
      simpa only [indexOf,show after.provider = RawLive.provider live from rfl,pEq] using current.registry.tips tip mem

/-- The actual reopened handle owns the same certified index, with a new
key. In particular subsequent proofs compose with `retained_complete` and
the usual receive/validate path rather than assuming a reconstructed book. -/
theorem openCut_complete {memory sdk root cut i s} (checked : CutAt memory sdk root cut i s) :
    At (openCut cut) s (fun out t => ∃ h,
      out = .ok h ∧ LiveAt memory sdk root h i t) := by
  obtain ⟨live,cell,selected⟩ := checked.storage
  obtain ⟨u,v,lock,read,owns,ready⟩ := memory.enter cell
  obtain ⟨h,w,opened,stored,frame,fresh⟩ := newHandle_at ready live
  obtain ⟨x,t,clear,unlock,_,_,preserve⟩ := memory.leave (m := cutCell cut) (memory.held_of frame owns) none
  refine ⟨.ok h,t,?_,h,rfl,⟨⟨live,preserve (fresh _ owns) stored,selected⟩,checked.selection,checked.registry⟩⟩
  unfold openCut
  rw [mutexAtomic]
  apply finallyIO _ (lifted unlock)
  have readIO : ((mutexRef (cutCell cut)).get : IO (Option RawLive)) u = .ok (some live) v := lifted read
  have clearIO : ((mutexRef (cutCell cut)).set none : IO Unit) w = .ok () x := lifted clear
  change ((liftM (cutCell cut).mutex.lock : IO Unit) >>= _) s = _
  simp only [bindIO, EST.bind, lifted lock, atomicBind, atomicGet, readIO, atomicLift, opened,
    atomicSet, clearIO, atomicPure, pureIO]

/-- The selected local comparison domain is nonempty and the incumbent is
allowed under the configured retention/anchor policy. -/
structure SelectionReady (i : Index) : Prop where
  incumbent : Selection.Permitted i.book.limits i.book.current.active i.book.current.active
  contender : ∃ t ∈ i.book.tips, Selection.Permitted i.book.limits i.book.current.active t.path

def nominationDecision (i : Index) : SelectionProbe.Transition :=
  match Selection.plan i.book with
  | .error reason => ⟨some ⟨i.book,none⟩,reason,none,0,false,none⟩
  | .ok key => ⟨some ⟨i.book,some key⟩,.checked,some key.rank,0,false,none⟩

/-- The exact public ticket and the internal saved nomination have the
same owner, generation, revision, winning rank and cut. -/
structure NominatedAt (h : Handle) (i : Index) (ticket : Ticket) (winner : Selection.Tip) : Prop where
  private mk ::
  chosen : Selection.nominate i.book = .ok winner
  saved : i.run.saved = some (Selection.ticket i.book winner)
  owner : (historical% Ticket.key) ticket = handleKey h
  invocation : (historical% Ticket.nomination) ticket = i.nomination
  generation : (historical% Ticket.generation) ticket = i.generation
  revision : (historical% Ticket.revision) ticket = i.revision
  rank : ticket.rank = winner.rank
  cut : ticket.commonHeight = Selection.cut i.book.current.active winner.path
  suffix : ticket.required = (Selection.replacement i.book winner).length

theorem nominate_complete {memory sdk root h i s}
    (current : LiveAt memory sdk root h i s) (policy : SelectionReady i)
    (storage : DecisionStorage memory h i .plan (nominationDecision i))
    (finalize : Finalize memory h i .plan) :
    At (nominate h) s (fun out t => ∃ ticket j winner,
      out = .ok ticket ∧ j.book = i.book ∧ LiveAt memory sdk root h j t ∧
        NominatedAt h j ticket winner ∧
        Selection.Greatest i.book.tips i.book.limits i.book.current.active winner) := by
  obtain ⟨live,cell,coordinates,session,controller,quiet⟩ := current.storage
  obtain ⟨eligible,known,permitted⟩ := policy.contender
  obtain ⟨winner,chosen⟩ := LocalHistory.nominate_of_eligible policy.incumbent
    ⟨eligible, Selection.eligible_iff.mpr ⟨known,permitted⟩⟩
  let key := Selection.ticket i.book winner
  let next : SelectionProbe.Session := ⟨i.book,some key⟩
  let step : SelectionProbe.Transition := ⟨some next,.checked,some winner.rank,0,false,none⟩
  have decision : nominationDecision i = step := by
    simp [nominationDecision, Selection.plan, chosen, key, step, next, Except.map, Selection.ticket]
  have best := Selection.greatest_of_eligible_work
    (fun tip member => (current.registry.tips tip (List.mem_filter.mp member).1).work current.registry.work)
    (Selection.nomination chosen).1
  have member : winner ∈ i.book.tips := best.1
  have unique : ∀ a ∈ i.book.tips, a.rank = winner.rank → a = winner :=
    fun a ha rank => current.registry.unique a ha winner member rank
  have allowance := publishAllowance_default (book := i.book) unique chosen
  let ticket := (historical% Ticket.mk) (handleKey h) (RawLive.invocation live) key.generation key.revision key.rank
    key.ancestor (SelectionProbe.publishAllowance next.book key none)
  have provider : i.provider = RawLive.provider live := congrArg Index.provider coordinates
  have invocation : i.invocation = RawLive.invocation live := congrArg Index.invocation coordinates
  let post := fun (out : Except Error Ticket) (t : World) => ∃ actual j winner,
    out = .ok actual ∧ j.book = i.book ∧ LiveAt memory sdk root h j t ∧
    NominatedAt h j actual winner ∧ Selection.Greatest i.book.tips i.book.limits i.book.current.active winner
  change At _ s post
  unfold nominate
  refine (withLive_at (post := fun out _ t => post out t) cell session ?_).weaken ?_
  · intro u lock ready
    unfoldHistorical checked
    let meaning := fun (pair : RawLive × Except Error Ticket) =>
        ∃ j, pair.2 = .ok ticket ∧ j.provider = i.provider ∧ SelectedAt j pair.1 ∧
        j.book = i.book ∧ Registry sdk root j ∧ NominatedAt h j ticket winner
    have ran := perform_at (post := meaning) ready lock session controller quiet (command := .plan)
      (answer := fun _ selected step saved _ =>
        if saved then do
          let some issued := selected.saved | throw (refusal step.status)
          return (historical% Ticket.mk) (handleKey h) (RawLive.invocation live) issued.generation
            issued.revision issued.rank issued.ancestor (SelectionProbe.publishAllowance selected.book issued none)
        else .error (.operational "mandatory spool"))
      (fun spool failed ctx t started => ?_)
    · refine ran.weaken ?_
      rintro ⟨after,out⟩ _ ⟨held,j,ret,pEq,selected,unchanged,registry,entered⟩
      exact ⟨held,fun _ stored _ => ⟨ticket,j,winner,ret,unchanged,
        ⟨⟨after,stored,selected⟩,pEq.symm ▸ current.selection,registry⟩,entered,best⟩⟩
    · have physical : Started u i.provider i.invocation [i.generation,i.revision] .plan spool failed ctx t := by
        simpa only [provider,invocation] using started
      have executed : TypedSelection.execute i.provider ctx spool failed i.run .plan t = .ok step t := by
        simp [TypedSelection.execute, SelectionProbe.perform, Selection.plan, chosen, key, step, next,
          Except.map, pureIO, Selection.ticket]
      obtain ⟨_,_,_,_,_,_,operation⟩ := physical.allocated
      have op : ctx.operation = some "workPlan" := congrArg AttemptContext.operation operation
      have required : ∃ row, selectionEvidence i.book.current (some i.run) ctx.operation
          (historicalOutcome ctx.invocation ctx.owner ctx.operation) step = some row := by
        simp [op, selectionEvidence]
      obtain ⟨w,sealed⟩ := seal_decision (decision ▸ storage) lock physical executed required
      obtain ⟨close,owns⟩ := finalize u spool failed ctx t lock physical (step,true) w sealed
      let after := finishCommand live .plan ctx step
      let j := indexOf after next
      have coords := finishCoordinates (command := .plan) (context := ctx)
        (show SelectedAt i live from ⟨coordinates,session,controller,quiet⟩)
        (show step.next = some next from rfl)
      have pEq : j.provider = i.provider := provider.symm
      refine ⟨(step,true),w,?_,rfl,close,owns,next,rfl,j,rfl,pEq,coords,rfl,?_,?_⟩
      · simpa only [provider] using sealed
      · refine ⟨current.registry.invariant,current.registry.work,?_,?_,current.registry.bounded,current.registry.unique⟩
        · change CheckedPath sdk j.provider root i.book.current.active
          rw [pEq]
          exact current.registry.active
        · intro tip mem
          rw [pEq]
          exact current.registry.tips tip mem
      · exact ⟨chosen,rfl,rfl,rfl,rfl,rfl,rfl,rfl,allowance⟩
  · rintro _ _ ⟨_,_,cert⟩
    exact cert

end Zcash.Validator.Historical.Proofs
