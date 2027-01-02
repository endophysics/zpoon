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
  last : Option Delivered
  incomplete : Option Delivered
  sink : Option (String → IO Unit)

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
  noticeRanks : ∀ row ∈ i.book.notices,
    row.1 ≤ i.book.notices.length ∧ i.book.notices.lookup row.1 = some row.2

/-- The selected incumbent and the retained evidence visible to the next
command. Generation, revision and refusal log are deliberately separate. -/
structure Retains (i j : Index) : Prop where
  provider : j.provider = i.provider
  active : j.book.current.active = i.book.current.active
  tips : j.book.tips = i.book.tips
  notices : j.book.notices = i.book.notices
  limits : j.book.limits = i.book.limits
  rank : j.rank = i.rank

theorem Registry.ofRetains {sdk root i j} (before : Registry sdk root i) (kept : Retains i j) :
    Registry sdk root j := by
  refine ⟨before.invariant,before.work,?_,?_,?_,?_,?_⟩
  · rw [kept.provider, kept.active]; exact before.active
  · rw [kept.provider, kept.tips]; exact before.tips
  · rw [kept.tips, kept.notices]; exact before.bounded
  · rw [kept.tips]; exact before.unique
  · rw [kept.notices]; exact before.noticeRanks

def indexOf (live : RawLive) (run : SelectionProbe.Session) : Index :=
  ⟨live.provider,run,live.rank,live.invocation,live.nomination,live.last,
    ((historical% observation) live run.book).incomplete,live.sink⟩

def SelectedAt (i : Index) (live : RawLive) : Prop :=
  i = indexOf live i.run ∧ live.actor.selection = some i.run ∧
  live.actor.controller = i.book.current

def Index.observation (i : Index) : Observation :=
  ⟨i.state,i.rank,i.generation,i.revision,i.last,i.incomplete⟩

theorem indexObservation (live : RawLive) (run : SelectionProbe.Session) :
    (indexOf live run).observation = (historical% observation) live run.book := rfl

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

/-- The actual public submission at its issued generation and revision.
Its receipt time may be later than the immutable notice with the same
parent and complete original bytes. -/
structure ReceivedAt (h : Handle) (i : Index) (value : Submission) (path : Path) : Prop where
  private mk ::
  key : (historical% Submission.key) value = handleKey h
  generation : (historical% Submission.generation) value = i.generation
  revision : (historical% Submission.revision) value = i.revision
  registered : ∃ original, i.book.notices.lookup value.rank = some ⟨value.parent,original⟩ ∧
    Selection.AttemptFor ⟨value.parent,original⟩ value.source
  identity : Selection.first i.book ⟨value.parent,value.source⟩ = some value.rank
  pending : Selection.findTip i.book value.rank = none
  parent : Selection.findTip i.book value.parent = some ⟨value.parent,path⟩
  position : value.rank ≤ i.book.notices.length

theorem ReceivedAt.clock {h i x p} (received : ReceivedAt h i x p) :
    x.source.receivedAt < 2 ^ 64 := by
  obtain ⟨_,_,attempt⟩ := received.registered
  exact attempt.2.2

/-- Capability-bearing commands continue only after their owner compares
equal to this handle's key. Other commands start directly after the read. -/
def commandOwner (h : Handle) : SelectionProbe.Command → Option (IO.Ref Unit)
  | .configure _ | .plan => none
  | .receive .. | .check .. | .rewind _ | .publish .. => some (handleKey h)

/-- The selected payload actually read by the command, after any required
owner comparison. Selection coordinates alone do not identify its actor. -/
structure SelectedLock (memory : Memory) (entry : World) (h : Handle) (i : Index)
    (command : SelectionProbe.Command) (live : RawLive) (s : World) : Prop where
  reached : SelectionCallEntry memory h entry (commandOwner h command) live s
  held : memory.held (handleCell h).mutex s
  selected : SelectedAt i live

theorem SelectedLock.direct {memory entry h i command live s}
    (cell : memory.cell (handleCell h) (some live) entry) (selected : SelectedAt i live)
    (lock : ReadLock memory h entry s) (mode : commandOwner h command = none := by rfl) :
    SelectedLock memory entry h i command live s :=
  ⟨mode.symm ▸ SelectionCallEntry.direct cell lock, lock.held, selected⟩

theorem SelectedLock.compared {memory entry h i command live s u}
    (cell : memory.cell (handleCell h) (some live) entry) (selected : SelectedAt i live)
    (lock : ReadLock memory h entry s)
    (same : (handleKey h).ptrEq (m := BaseIO) (handleKey h) s = .mk true u)
    (frame : memory.unchanged s u) (mode : commandOwner h command = some (handleKey h) := by rfl) :
    SelectedLock memory entry h i command live u :=
  ⟨mode.symm ▸ SelectionCallEntry.compared cell lock same, memory.held_of frame lock.held, selected⟩

theorem SelectedLock.commandLock {memory entry h i command live s} (lock : SelectedLock memory entry h i command live s) :
    CommandLock memory h entry s := by
  obtain ⟨t,u,locked,read,owner⟩ := lock.reached.reached
  refine ⟨lock.held,t,u,live,locked,read,?_⟩
  cases command <;> first | exact .inl owner | exact .inr owner

/-- Reached output and cleanup service after the genuine sealed command,
on either side of the spool gate. `none` is the absence of a sink while
`some false` is a requested report that could not be completed. -/
def Finalize (memory : Memory) (entry : World) (h : Handle) (i : Index) (command : SelectionProbe.Command) : Prop :=
  ∀ {live} s spool failed context t, SelectedLock memory entry h i command live s →
    Started s i.provider i.invocation [i.generation,i.revision] command spool failed context t →
    ∀ result u, TypedSelection.runSealed i.provider context spool failed i.run command t = .ok result u →
      ∃ output, FinishHost memory (handleCell h).mutex live context spool result.1 result.2 u output

/-- No output service is needed on a handle configured without a sink. -/
theorem Finalize.noSink {entry} {memory h i command} (absent : i.sink = none)
    (cleanup : ∀ s spool context failed t result u,
      CommandLock memory h entry s →
      Started s i.provider i.invocation [i.generation,i.revision] command spool failed context t →
      TypedSelection.runSealed i.provider context spool failed i.run command t = .ok result u →
      SpoolClose memory spool u ∧ memory.held (handleCell h).mutex u) :
    Finalize memory entry h i command := by
  intro live s spool failed context t lock started result u ran
  have mode : live.sink = none := (congrArg Index.sink lock.selected.1).symm.trans absent
  obtain ⟨close,owns⟩ := cleanup s spool context failed t result u lock.commandLock started ran
  exact ⟨none,⟨u,by simp [mode],close,owns⟩⟩

/-- Temporary actor storage, presentation through the actual callback, and
cleanup for one reached sealed command. No commitment is required. -/
def SinkOutput (memory : Memory) (h : Handle) (live : RawLive)
    (context : AttemptContext) (spool : Attempts) (step : SelectionProbe.Transition) (saved : Bool)
    (sink : String → IO Unit) (complete : Bool) (u : World) : Prop :=
  ∃ (ref : IO.Ref Actor) (a b v : World), IO.mkRef live.actor u = .mk ref a ∧
    OutputPrimitives sink publicSnapshot ref live.actor context spool step saved complete a b ∧
    (ref.get : IO Actor) b = .ok (finishActor live.actor context step saved (some complete)) v ∧
    SpoolClose memory spool v ∧ memory.held (handleCell h).mutex v

theorem SinkOutput.finish {memory h live context spool step saved sink complete u}
    (service : SinkOutput memory h live context spool step saved sink complete u)
    (configured : live.sink = some sink) :
    FinishHost memory (handleCell h).mutex live context spool step saved u (some complete) := by
  obtain ⟨ref,a,b,v,allocate,report,read,close,owns⟩ := service
  refine ⟨v,?_,close,owns⟩
  rw [configured]
  exact ⟨ref,a,b,allocate,report,read⟩

def SinkOutputHost (memory : Memory) (entry : World) (h : Handle) (i : Index)
    (command : SelectionProbe.Command) (sink : String → IO Unit) (complete : Bool) : Prop :=
  ∀ {live} s spool failed context t, SelectedLock memory entry h i command live s →
    Started s i.provider i.invocation [i.generation,i.revision] command spool failed context t →
    ∀ result u, TypedSelection.runSealed i.provider context spool failed i.run command t = .ok result u →
      SinkOutput memory h live context spool result.1 result.2 sink complete u

/-- It suffices to supply primitives for the single entry payload, without
providing a reference store for other actors with the same observations. -/
theorem SinkOutputHost.ofPayload {memory entry h i command sink complete payload}
    (cell : memory.cell (handleCell h) (some payload) entry)
    (supply : ∀ s spool failed context t, SelectedLock memory entry h i command payload s →
      Started s i.provider i.invocation [i.generation,i.revision] command spool failed context t →
      ∀ result u, TypedSelection.runSealed i.provider context spool failed i.run command t = .ok result u →
        SinkOutput memory h payload context spool result.1 result.2 sink complete u) :
    SinkOutputHost memory entry h i command sink complete := by
  intro live s spool failed context t lock started result u ran
  obtain rfl := lock.reached.payload_eq cell
  exact supply s spool failed context t lock started result u ran

/-- Returning sink service concerns exactly the configured callback. The
caller can supply either complete output or a caught delivery failure. -/
theorem Finalize.withSink {entry} {memory h i command sink} (configured : i.sink = some sink)
    (complete : Bool) (supply : SinkOutputHost memory entry h i command sink complete) :
    Finalize memory entry h i command := by
  intro live s spool failed context t lock started result u ran
  have mode : live.sink = some sink := (congrArg Index.sink lock.selected.1).symm.trans configured
  exact ⟨some complete, (supply s spool failed context t lock started result u ran).finish mode⟩

/-- Capacity and physical append at the initial cursor of a command with
no attempts. The required bytes are measured from its deterministic row. -/
def DecisionStorage (memory : Memory) (entry : World) (h : Handle) (i : Index) (command : SelectionProbe.Command)
    (step : SelectionProbe.Transition) : Prop :=
  ∀ s spool failed context t, CommandLock memory h entry s →
    Started s i.provider i.invocation [i.generation,i.revision] command spool failed context t →
    let outcome := historicalOutcome context.invocation context.owner context.operation
    let trace := SelectionDecisionTrace.canonical i.book.current outcome step
    ∃ capacity cursor, RowPrimitives spool failed capacity t 0 (fragmentBytes trace.fragments) cursor

theorem findTip_member {b rank t} (found : Selection.findTip b rank = some t) :
    t ∈ b.tips := List.mem_of_find?_eq_some found

theorem findTip_rank {b rank t} (found : Selection.findTip b rank = some t) : t.rank = rank := by
  have p := List.find?_some found
  exact Nat.beq_eq.mp p

private theorem emptyRegistry {sdk p root limits sink} (valid : StateInvariant root)
    (work : Selection.GenesisWork root root.chainWork) :
    Registry sdk root ⟨p,⟨Selection.start ⟨⟨root,[]⟩,0⟩ limits,none⟩,0,1,0,none,none,sink⟩ := by
  let path : Path := ⟨root,[]⟩
  have empty : CheckedPath sdk p root path := ⟨⟨.here,by simp [path]⟩,by simp [path]⟩
  refine ⟨valid,work,empty,?_,?_,?_,?_⟩
  · intro t h
    have eq : t = (⟨0,path⟩ : Selection.Tip) := List.mem_singleton.mp h
    exact eq ▸ empty
  · intro t h
    have eq : t = (⟨0,path⟩ : Selection.Tip) := List.mem_singleton.mp h
    exact eq ▸ Nat.le_refl 0
  · intro a ha b hb _
    exact (List.mem_singleton.mp ha).trans (List.mem_singleton.mp hb).symm
  · intro _ h
    exact (List.not_mem_nil h).elim

/-- Independent configured genesis and the selected embedded key artifacts
produce the actual public handle. Its witness carries the original checked
state, the exact opening profile, and the configured selection limits. -/
theorem openGenesis_complete_coordinates {memory : Memory} {sdk cfg raw s}
    (source : Opening sdk cfg.profile raw) (execution : cfg.execution = .local sdk)
    (keys : Parameters) (refs : StartHost) (physical : refs.live 9 s)
    (allocation : ∀ p root t, RawLocalOpening.Opened refs keys sdk cfg.profile raw p root t → ReadyToOpen memory cfg p root t) :
    At (openGenesis cfg raw) s (fun out t => ∃ h i root,
      out = .ok h ∧ i.state = root ∧ i.rank = 0 ∧ i.generation = 0 ∧
      LocalHeader.GenesisSource cfg.profile raw root ∧ GenesisDerived cfg.profile root ∧
      Selection.findTip i.book 0 = some ⟨0,⟨root,[]⟩⟩ ∧ (∀ input, i.fresh 0 input) ∧
      i.sink = cfg.sink ∧ i.book.limits = cfg.limits ∧ LiveAt memory sdk root h i t ∧
      i.book.tips = [⟨0,⟨root,[]⟩⟩] ∧ i.run.saved = none) := by
  obtain ⟨p,root,u,opened,capability⟩ := RawLocalOpening.startLocal_complete source keys refs physical
  let c : Controller := ⟨⟨root,[]⟩,0⟩
  let run : SelectionProbe.Session := ⟨Selection.start c cfg.limits,none⟩
  let actor : Actor := {controller := c, selection := some run}
  let live := RawLive.mk p actor 0 1 0 cfg.sink none
  obtain ⟨h,t,new,stored,_,_⟩ := newHandle_at (allocation p root u capability).1 live (allocation p root u capability).2
  refine ⟨.ok h,t,?_,h,indexOf live run,root,rfl,rfl,rfl,rfl,capability.genesis,capability.derived,
    rfl,(fun _ _ impossible => False.elim (List.not_mem_nil impossible)),rfl,rfl,
    ⟨⟨live,stored,rfl,rfl,rfl⟩,⟨BranchProbe.LocalSource.StartupSelection.ofCapability capability.toCapability⟩,
      emptyRegistry capability.invariant capability.work⟩,rfl,rfl⟩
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

theorem openGenesis_complete {memory : Memory} {sdk cfg raw s}
    (source : Opening sdk cfg.profile raw) (execution : cfg.execution = .local sdk)
    (keys : Parameters) (refs : StartHost) (physical : refs.live 9 s)
    (allocation : ∀ p root t, RawLocalOpening.Opened refs keys sdk cfg.profile raw p root t → ReadyToOpen memory cfg p root t) :
    At (openGenesis cfg raw) s (fun out t => ∃ h i root,
      out = .ok h ∧ i.state = root ∧ i.rank = 0 ∧ i.generation = 0 ∧
      LocalHeader.GenesisSource cfg.profile raw root ∧ GenesisDerived cfg.profile root ∧
      Selection.findTip i.book 0 = some ⟨0,⟨root,[]⟩⟩ ∧ (∀ input, i.fresh 0 input) ∧
      i.sink = cfg.sink ∧ LiveAt memory sdk root h i t) :=
  (openGenesis_complete_coordinates source execution keys refs physical allocation).weaken
    (by rintro _ _ ⟨h,i,root,out,state,rank,gen,opened,derived,hit,fresh,sink,_,live,_⟩
        exact ⟨h,i,root,out,state,rank,gen,opened,derived,hit,fresh,sink,live⟩)

/-- Re-acquire a retained parent from its checked rank. The returned parent
uses this handle's owner token, including on a reopened checked cut. -/
theorem retained_complete {memory sdk root h i s} {rank : Nat} {path : Path}
    (current : LiveAt memory sdk root h i s)
    (represented : Selection.findTip i.book rank = some ⟨rank,path⟩) :
    At (retained h rank) s (fun out t => ∃ value,
      out = .ok value ∧ value.rank = rank ∧ RetainedAt h i value path ∧ LiveAt memory sdk root h i t) := by
  obtain ⟨live,cell,coordinates,session,controller⟩ := current.storage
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
  exact At.pure ⟨⟨locked,.keep⟩,fun _ stored _ => ⟨value,rfl,rfl,⟨rfl,represented,rfl,rfl,rfl⟩,
    ⟨⟨live,stored,coordinates,session,controller⟩,current.selection,current.registry⟩⟩⟩

/-- `observe` reads the index's actual last result and retained incomplete
report; it does not call the validator or replay publication. -/
theorem observe_complete {memory sdk root h i s} (current : LiveAt memory sdk root h i s) :
    At (observe h) s (fun out t => out = .ok i.observation ∧ LiveAt memory sdk root h i t) := by
  obtain ⟨live,cell,coordinates,session,controller⟩ := current.storage
  unfold observe
  refine (withLive_at cell session ?_).weaken (by rintro _ _ ⟨_,_,cert⟩; exact cert)
  intro u locked _
  have actual : (historical% observation) live i.book = i.observation := by
    rw [← indexObservation]
    exact (congrArg Index.observation coordinates).symm
  exact At.pure ⟨⟨locked,.keep⟩,fun _ stored _ => ⟨congrArg Except.ok actual,
    ⟨⟨live,stored,coordinates,session,controller⟩,current.selection,current.registry⟩⟩⟩

theorem finishCoordinates {live command context step saved output next}
    (after : (selectedInstall live.actor.controller live.actor.selection step saved).selection = some next) :
    SelectedAt (indexOf (finishCommand live command context step saved output) next)
      (finishCommand live command context step saved output) := by
  have view := finishActor_coordinates live.actor context step saved output
  refine ⟨rfl,view.2.trans after,view.1.trans ?_⟩
  change ((selectedInstall live.actor.controller live.actor.selection step saved).selection.map
    (·.book.current)).getD live.actor.controller = _
  rw [after]
  rfl

theorem acknowledgedSelection {live : RawLive} {step : SelectionProbe.Transition} {next}
    (after : step.next = some next) :
    (selectedInstall live.actor.controller live.actor.selection step true).selection = some next := after

theorem finishIndex_provider {live command ctx step saved output next} :
    (indexOf (finishCommand live command ctx step saved output) next).provider = live.provider := rfl

/-- The report is independent of publication. A later successful delivery
preserves the latest incomplete report while advancing the invocation. -/
structure ReportedAt (i j : Index) (command : SelectionProbe.Command)
    (committed : Bool) (progress : Nat) (delivery : Delivery) : Prop where
  invocation : j.invocation = i.invocation + 1
  last : j.last = some ⟨i.invocation,some command.name,j.generation,committed,progress,delivery⟩
  incomplete : j.incomplete = if delivery = .incomplete then j.last else i.incomplete
  sink : j.sink = i.sink

theorem finishReported {i live command context step saved output next}
    (old : SelectedAt i live)
    (chosen : SelectedAt (indexOf (finishCommand live command context step saved output) next)
      (finishCommand live command context step saved output))
    (operations : context.operation = some command.name)
    (invocation : context.invocation = i.invocation) :
    ReportedAt i (indexOf (finishCommand live command context step saved output) next)
      command (saved && step.committed) step.progress (outputDelivery output) := by
  have inv : live.invocation = i.invocation := (congrArg Index.invocation old.1).symm
  have generation := congrArg Controller.generation chosen.2.2
  have previous : i.incomplete = ((historical% observation) live i.book).incomplete :=
    congrArg Index.incomplete old.1
  refine ⟨congrArg (· + 1) inv,?_,?_,(congrArg Index.sink old.1).symm⟩
  · change some (⟨live.invocation,context.operation,
      (finishActor live.actor context step saved output).controller.generation,
      saved && step.committed,step.progress,outputDelivery output⟩ : Delivered) = _
    rw [inv,operations]
    exact congrArg (fun n => some (⟨i.invocation,some command.name,n,saved && step.committed,
      step.progress,outputDelivery output⟩ : Delivered)) generation
  · rw [previous]
    have recordedInvocation : context.invocation = live.invocation := invocation.trans inv.symm
    have fields := historicalOutcome_fields context step
      (selectedInstall live.actor.controller live.actor.selection step saved) command operations
    cases output with
    | none =>
      simp only [outputDelivery, show Outcome.Delivery.notRequested ≠ Outcome.Delivery.incomplete by decide, ↓reduceIte]
      change ((finishActor live.actor context step saved none).incomplete.map _) = live.actor.incomplete.map _
      rw [finishActor_keep_incomplete live.actor context step saved none (by decide)]
    | some complete =>
      cases complete
      · simp only [outputDelivery, ↓reduceIte]
        unfold indexOf finishCommand finishActor
        unfoldHistorical observation
        simp only [RawLive.actor, RawLive.last, Actor.delivered, Bool.false_eq_true, ↓reduceIte,
          Option.map, fields.1, fields.2.1, fields.2.2.1, fields.2.2.2, recordedInvocation]
        rfl
      · simp only [outputDelivery, show Outcome.Delivery.complete ≠ Outcome.Delivery.incomplete by decide, ↓reduceIte]
        change ((finishActor live.actor context step saved (some true)).incomplete.map _) =
          live.actor.incomplete.map _
        rw [finishActor_keep_incomplete live.actor context step saved (some true) (by decide)]

-- A no-attempt command needs at most one final decision append. Both the
-- branch and its row are derived here; neither return is a host premise.
private theorem seal_decision {entry} {memory h i command step s}
    (host : DecisionStorage memory entry h i command step)
    {spool failed ctx t}
    (held : CommandLock memory h entry s)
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

/-- Physical read-only service when no attempt or decision row is needed. -/
def FlagRead (memory : Memory) (entry : World) (h : Handle) (i : Index) (command : SelectionProbe.Command) : Prop :=
  ∀ s spool failed context t, CommandLock memory h entry s →
    Started s i.provider i.invocation [i.generation,i.revision] command spool failed context t →
    ∃ u, (failed.get : IO Bool) t = .ok false u

theorem seal_unchanged {i : Index} {command step spool failed ctx t u}
    (executed : TypedSelection.execute i.provider ctx spool failed i.run command t = .ok step t)
    (noRow : selectionEvidence i.book.current (some i.run) ctx.operation
      (historicalOutcome ctx.invocation ctx.owner ctx.operation) step = none)
    (clear : (failed.get : IO Bool) t = .ok false u) :
    TypedSelection.runSealed i.provider ctx spool failed i.run command t = .ok (step,true) u := by
  simp only [TypedSelection.runSealed,sealSelected,bindIO,EST.bind,executed,noRow,clear,pureIO]
  rfl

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

/-- Reception checks representation, not consensus authorization. An
exactly framed block may still be invalid at any original occurrence. -/
def Framed (input : Input) : Prop :=
  input.raw.size ≤ Zcash.Types.maxBlockBytes ∧
  ∃ view, Zcash.Block.Supported.decodeExact (BranchProbe.LocalSource.cursor input) = .ok view

theorem frameOfSource {sdk parent input child} (edge : Valid sdk parent input child) : Framed input := by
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
  have read : Selection.receiveExact i.book ⟨rank,input⟩ =
      .ok (receiveBook i rank input,i.book.notices.length+1) := by
    change Zcash.Block.Supported.decodeExact ⟨input.raw,0,input.raw.size⟩ = _ at decoded
    simp [Selection.receiveExact, Nat.not_lt_of_ge bounded, decoded, Selection.register, unseen,
      receiveBook, pure, Except.pure]
  simp [TypedSelection.execute, SelectionProbe.perform, read, receiveDecision, receiveBook, Index.revision,pureIO]

/-- A new notice, not duplicate delivery: the submission owns the next
rank and its revision supersedes all previously issued submissions. -/
structure RegisteredAt (i j : Index) (parent : Nat) (input : Input) (x : Submission) : Prop where
  rank : x.rank = i.book.notices.length + 1
  notices : j.book.notices = (x.rank,⟨parent,input⟩) :: i.book.notices
  revision : j.revision = i.revision + 1
  generation : j.generation = i.generation
  limits : j.book.limits = i.book.limits
  refusals : j.book.refusals = i.book.refusals
  saved : j.run.saved = i.run.saved
  nomination : j.nomination = i.nomination
  report : ∃ delivery, ReportedAt i j (.receive ⟨parent,input⟩ wireRefusal) false 0 delivery

/-- Reception binds original bytes and the retained parent without assuming
that any of the later authorization or commitment checks succeed. -/
theorem receive_framed_coordinates {memory sdk root h i s parent path input}
    (current : LiveAt memory sdk root h i s) (parentAt : RetainedAt h i parent path)
    (framed : Framed input) (clock : input.receivedAt < 2 ^ 64)
    (fresh : i.fresh parent.rank input)
    (storage : DecisionStorage memory s h i (.receive ⟨parent.rank,input⟩ wireRefusal)
      (receiveDecision i parent.rank input))
    (finalize : Finalize memory s h i (.receive ⟨parent.rank,input⟩ wireRefusal)) :
    At (receive h parent input) s (fun out t => ∃ submitted j,
      out = .ok submitted ∧ submitted.source = input ∧ submitted.parent = parent.rank ∧
      j.state = i.state ∧ LiveAt memory sdk root h j t ∧ ReceivedAt h j submitted path ∧
      j.provider = i.provider ∧ j.book.tips = i.book.tips ∧ j.book.current = i.book.current ∧
      j.rank = i.rank ∧ RegisteredAt i j parent.rank input submitted) := by
  obtain ⟨live,cell,coordinates,session,controller⟩ := current.storage
  obtain ⟨size,view,decode⟩ := framed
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
    j.state = i.state ∧ LiveAt memory sdk root h j t ∧ ReceivedAt h j actual path ∧
    j.provider = i.provider ∧ j.book.tips = i.book.tips ∧ j.book.current = i.book.current ∧ j.rank = i.rank ∧
      RegisteredAt i j parent.rank input actual
  change At _ s post
  unfold receive
  refine (withLive_entry (post := fun out _ t => post out t) cell session ?_).weaken ?_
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
        j.state = i.state ∧ Registry sdk root j ∧ ReceivedAt h j submitted path ∧
        j.book.tips = i.book.tips ∧ j.book.current = i.book.current ∧ j.rank = i.rank ∧
        RegisteredAt i j parent.rank input submitted
    have did := perform_at (m := (handleCell h).mutex) (post := meaning) (memory.available_of transfer ready)
      controller (command := cmd)
      (answer := fun _ selected step saved _ =>
        if saved then (historical% receiveResult) h parent input selected step
        else .error (.operational .spool "mandatory spool"))
      (fun spool failed ctx t started => ?_)
    · refine did.weaken ?_
      rintro ⟨after,out⟩ _ ⟨held,j,ret,pEq,selected,unchanged,registry,received,tips,incumbent,rankKept,notice⟩
      exact ⟨held,fun _ stored _ => ⟨submitted,j,ret,rfl,rfl,unchanged,
        ⟨⟨after,stored,selected⟩,pEq.symm ▸ current.selection,registry⟩,received,pEq,tips,incumbent,rankKept,notice⟩⟩
    · have physical : Started v i.provider i.invocation [i.generation,i.revision] cmd spool failed ctx t := by
        simpa only [provider,invocation] using started
      have atLock := lock.compared key transfer
      have required : ∃ row, selectionEvidence i.book.current (some i.run) ctx.operation
          (historicalOutcome ctx.invocation ctx.owner ctx.operation) step = some row := by
        simp [selectionEvidence, step, receiveDecision, receiveBook, Index.revision, bne]
      obtain ⟨w,ran⟩ := seal_decision storage atLock physical
        (receiveExec fresh below decode ctx spool failed t) required
      obtain ⟨output,service⟩ := finalize v spool failed ctx t
        (SelectedLock.compared cell ⟨coordinates,session,controller⟩ lock key transfer) physical (step,true) w ran
      let after := finishCommand live cmd ctx step true output
      let j := indexOf after next
      have coords := finishCoordinates (command := cmd) (context := ctx) (output := output)
        (acknowledgedSelection (live := live) (show step.next = some next from rfl))
      have pEq : j.provider = i.provider := provider.symm
      obtain ⟨_,_,_,_,_,_,contextEq⟩ := physical.allocated
      have report := finishReported (show SelectedAt i live from ⟨coordinates,session,controller⟩)
        coords (congrArg AttemptContext.operation contextEq) (congrArg AttemptContext.invocation contextEq)
      refine ⟨(step,true),w,?_,output,service,next,rfl,j,rfl,pEq,coords,rfl,?_,?_,rfl,rfl,
        (congrArg Index.rank coordinates).symm,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,
          (congrArg Index.nomination coordinates).symm,outputDelivery output,report⟩⟩
      · simpa only [provider] using ran
      · refine ⟨current.registry.invariant,current.registry.work,?_,?_,?_,?_,?_⟩
        · change CheckedPath sdk j.provider root i.book.current.active
          rw [pEq]
          exact current.registry.active
        · intro tip mem
          rw [pEq]
          exact current.registry.tips tip mem
        · intro tip mem
          exact (current.registry.bounded tip mem).trans (Nat.le_succ _)
        · exact current.registry.unique
        · change ∀ row ∈ (rank,⟨parent.rank,input⟩) :: i.book.notices,
            row.1 ≤ rank ∧ ((rank,⟨parent.rank,input⟩) :: i.book.notices).lookup row.1 = some row.2
          intro row member
          rcases List.mem_cons.mp member with rfl | earlier
          · simp
          · obtain ⟨bound,found⟩ := current.registry.noticeRanks row earlier
            have below : row.1 < rank := Nat.lt_succ_of_le bound
            have different : (row.1 == rank) = false :=
              Bool.eq_false_of_not_eq_true (fun eq => (Nat.ne_of_lt below) (Nat.beq_eq.mp eq))
            exact ⟨Nat.le_of_lt below, by simp only [List.lookup_cons, different, found]⟩
      · refine ⟨rfl,rfl,rfl,⟨input,?_,rfl,Nat.le_refl _,clock⟩,?_,?_,
          parentAt.hit,show rank ≤ rank from Nat.le_refl _⟩
        · change List.lookup rank ((rank,⟨parent.rank,input⟩) :: i.book.notices) = _
          simp only [List.lookup_cons,beq_self_eq_true]
          rfl
        · change Selection.first (receiveBook i parent.rank input) ⟨parent.rank,input⟩ = some rank
          simp [receiveBook,Selection.first,rank]
        · exact lookupAbsent (fun tip mem => Nat.lt_succ_of_le (current.registry.bounded tip mem))
  · rintro _ _ ⟨_,_,cert⟩
    exact cert

theorem receive_framed {memory sdk root h i s parent path input}
    (current : LiveAt memory sdk root h i s) (parentAt : RetainedAt h i parent path)
    (framed : Framed input) (clock : input.receivedAt < 2 ^ 64)
    (fresh : i.fresh parent.rank input)
    (storage : DecisionStorage memory s h i (.receive ⟨parent.rank,input⟩ wireRefusal)
      (receiveDecision i parent.rank input))
    (finalize : Finalize memory s h i (.receive ⟨parent.rank,input⟩ wireRefusal)) :
    At (receive h parent input) s (fun out t => ∃ submitted j,
      out = .ok submitted ∧ submitted.source = input ∧ submitted.parent = parent.rank ∧
      j.state = i.state ∧ LiveAt memory sdk root h j t ∧ ReceivedAt h j submitted path ∧
      j.provider = i.provider ∧ j.book.tips = i.book.tips ∧ j.book.current = i.book.current) :=
  (receive_framed_coordinates current parentAt framed clock fresh storage finalize).weaken
    (by rintro _ _ ⟨x,j,out,bytes,parent,stable,live,received,p,tips,incumbent,_⟩
        exact ⟨x,j,out,bytes,parent,stable,live,received,p,tips,incumbent⟩)

theorem receive_complete {memory sdk root h i s parent path input child}
    (current : LiveAt memory sdk root h i s) (parentAt : RetainedAt h i parent path)
    (source : Valid sdk path.state input child) (clock : input.receivedAt < 2 ^ 64)
    (fresh : i.fresh parent.rank input)
    (storage : DecisionStorage memory s h i (.receive ⟨parent.rank,input⟩ wireRefusal)
      (receiveDecision i parent.rank input))
    (finalize : Finalize memory s h i (.receive ⟨parent.rank,input⟩ wireRefusal)) :
    At (receive h parent input) s (fun out t => ∃ submitted j,
      out = .ok submitted ∧ submitted.source = input ∧ submitted.parent = parent.rank ∧
      j.state = i.state ∧ LiveAt memory sdk root h j t ∧ ReceivedAt h j submitted path) :=
  (receive_framed current parentAt (frameOfSource source) clock fresh storage finalize).weaken
    (by rintro _ _ ⟨x,j,out,bytes,parent,stable,live,received,_⟩
        exact ⟨x,j,out,bytes,parent,stable,live,received⟩)

/-- Re-reception names the same immutable notice, using a distinct, no
earlier representable receipt time. The notice remains unchanged while the
returned submission has the new time and current ownership coordinates. -/
theorem receive_again_coordinates {memory sdk root h i s parent path input original rank}
    (current : LiveAt memory sdk root h i s) (parentAt : RetainedAt h i parent path)
    (framed : Framed input) (attempt : Selection.AttemptFor ⟨parent.rank,original⟩ input)
    (seen : Selection.first i.book ⟨parent.rank,input⟩ = some rank)
    (registered : i.book.notices.lookup rank = some ⟨parent.rank,original⟩)
    (pending : Selection.findTip i.book rank = none) (position : rank ≤ i.book.notices.length)
    (flag : FlagRead memory s h i (.receive ⟨parent.rank,input⟩ wireRefusal))
    (finalize : Finalize memory s h i (.receive ⟨parent.rank,input⟩ wireRefusal)) :
    At (receive h parent input) s (fun out t => ∃ submitted j,
      out = .ok submitted ∧ submitted.source = input ∧ submitted.parent = parent.rank ∧
      submitted.rank = rank ∧ j.book = i.book ∧ LiveAt memory sdk root h j t ∧
      ReceivedAt h j submitted path ∧ j.provider = i.provider ∧ j.rank = i.rank ∧
      j.run.saved = i.run.saved ∧
      ∃ delivery, ReportedAt i j (.receive ⟨parent.rank,input⟩ wireRefusal) false 0 delivery) := by
  obtain ⟨live,cell,coordinates,session,controller⟩ := current.storage
  obtain ⟨size,view,decode⟩ := framed
  have below := current.registry.bounded _ (findTip_member parentAt.hit)
  let cmd : SelectionProbe.Command := .receive ⟨parent.rank,input⟩ wireRefusal
  let step : SelectionProbe.Transition := ⟨some i.run,.duplicate,some rank,0,false,none⟩
  let submitted := (historical% Submission.mk) (handleKey h) i.generation i.revision rank parent.rank input
  have provider : i.provider = RawLive.provider live := congrArg Index.provider coordinates
  have invocation : i.invocation = RawLive.invocation live := congrArg Index.invocation coordinates
  let post := fun (out : Except Error Submission) (t : World) => ∃ actual j,
    out = .ok actual ∧ actual.source = input ∧ actual.parent = parent.rank ∧
    actual.rank = rank ∧ j.book = i.book ∧ LiveAt memory sdk root h j t ∧
    ReceivedAt h j actual path ∧ j.provider = i.provider ∧ j.rank = i.rank ∧
    j.run.saved = i.run.saved ∧ ∃ delivery, ReportedAt i j cmd false 0 delivery
  change At _ s post
  unfold receive
  refine (withLive_entry (post := fun out _ t => post out t) cell session ?_).weaken
    (by rintro _ _ ⟨_,_,accepted⟩; exact accepted)
  intro u lock ready
  obtain ⟨v,key,transfer⟩ := memory.sameKey (handleKey h) ready
  have same : ((handleKey h).ptrEq ((historical% Retained.key) parent) : IO Bool) u = .ok true v := by
    rw [parentAt.key]; exact lifted key
  apply bind_at same
  simp only [↓reduceIte,Nat.not_lt_of_ge size,Nat.not_le_of_lt attempt.2.2]
  unfoldHistorical checked
  let meaning := fun (pair : RawLive × Except Error Submission) =>
    ∃ j, pair.2 = .ok submitted ∧ j.provider = i.provider ∧ j.book = i.book ∧ SelectedAt j pair.1 ∧
      Registry sdk root j ∧ ReceivedAt h j submitted path ∧ j.rank = i.rank ∧
      j.run.saved = i.run.saved ∧ ∃ delivery, ReportedAt i j cmd false 0 delivery
  have did := perform_at (m := (handleCell h).mutex) (post := meaning) (memory.available_of transfer ready)
    controller (command := cmd)
    (answer := fun _ selected step saved _ =>
      if saved then (historical% receiveResult) h parent input selected step
      else .error (.operational .spool "mandatory spool"))
    (fun spool failed ctx t started => ?_)
  · refine did.weaken ?_
    rintro ⟨after,out⟩ _ ⟨held,j,ret,pEq,book,selected,registry,received,rankKept,saved,report⟩
    exact ⟨held,fun _ stored _ => ⟨submitted,j,ret,rfl,rfl,rfl,book,
      ⟨⟨after,stored,selected⟩,pEq.symm ▸ current.selection,registry⟩,received,pEq,rankKept,saved,report⟩⟩
  · have physical : Started v i.provider i.invocation [i.generation,i.revision] cmd spool failed ctx t := by
      simpa only [provider,invocation] using started
    have atLock := lock.compared key transfer
    have read : Selection.receiveExact i.book ⟨parent.rank,input⟩ = .ok (i.book,rank) := by
      change Zcash.Block.Supported.decodeExact ⟨input.raw,0,input.raw.size⟩ = _ at decode
      simp [Selection.receiveExact,Nat.not_lt_of_ge below,decode,Selection.register,seen,pure,Except.pure]
    have executed : TypedSelection.execute i.provider ctx spool failed i.run cmd t = .ok step t := by
      simp [cmd,step,TypedSelection.execute,SelectionProbe.perform,read,pureIO]
    obtain ⟨_,_,_,_,_,_,contextEq⟩ := physical.allocated
    have op : ctx.operation = some cmd.name := congrArg AttemptContext.operation contextEq
    have noRow : selectionEvidence i.book.current (some i.run) ctx.operation
        (historicalOutcome ctx.invocation ctx.owner ctx.operation) step = none := by
      have receiveOp : ctx.operation = some "workReceive" := op
      simp [selectionEvidence,receiveOp,step]
    obtain ⟨w,clear⟩ := flag v spool failed ctx t atLock physical
    have ran := seal_unchanged executed noRow clear
    obtain ⟨output,service⟩ := finalize v spool failed ctx t
      (SelectedLock.compared cell ⟨coordinates,session,controller⟩ lock key transfer) physical (step,true) w ran
    let j := indexOf (finishCommand live cmd ctx step true output) i.run
    have coords := finishCoordinates (command := cmd) (context := ctx) (output := output)
      (acknowledgedSelection (live := live) (show step.next = some i.run from rfl))
    have pEq : j.provider = i.provider := provider.symm
    have registry : Registry sdk root j :=
      current.registry.ofRetains ⟨pEq,rfl,rfl,rfl,rfl,(congrArg Index.rank coordinates).symm⟩
    have report := finishReported (show SelectedAt i live from ⟨coordinates,session,controller⟩)
      coords op (congrArg AttemptContext.invocation contextEq)
    refine ⟨(step,true),w,?_,output,service,i.run,rfl,j,rfl,pEq,rfl,coords,registry,
      ⟨rfl,rfl,rfl,⟨original,registered,attempt⟩,seen,pending,parentAt.hit,position⟩,
      (congrArg Index.rank coordinates).symm,rfl,outputDelivery output,report⟩
    simpa only [provider] using ran

theorem receive_again {memory sdk root h i s parent path input original rank}
    (current : LiveAt memory sdk root h i s) (parentAt : RetainedAt h i parent path)
    (framed : Framed input) (attempt : Selection.AttemptFor ⟨parent.rank,original⟩ input)
    (seen : Selection.first i.book ⟨parent.rank,input⟩ = some rank)
    (registered : i.book.notices.lookup rank = some ⟨parent.rank,original⟩)
    (pending : Selection.findTip i.book rank = none) (position : rank ≤ i.book.notices.length)
    (flag : FlagRead memory s h i (.receive ⟨parent.rank,input⟩ wireRefusal))
    (finalize : Finalize memory s h i (.receive ⟨parent.rank,input⟩ wireRefusal)) :
    At (receive h parent input) s (fun out t => ∃ submitted j,
      out = .ok submitted ∧ submitted.source = input ∧ submitted.parent = parent.rank ∧
      submitted.rank = rank ∧ j.book = i.book ∧ LiveAt memory sdk root h j t ∧
      ReceivedAt h j submitted path ∧ j.provider = i.provider ∧
      ∃ delivery, ReportedAt i j (.receive ⟨parent.rank,input⟩ wireRefusal) false 0 delivery) :=
  (receive_again_coordinates current parentAt framed attempt seen registered pending position flag finalize).weaken
    (by rintro _ _ ⟨x,j,out,bytes,parent,rank,book,live,received,p,_,_,report⟩
        exact ⟨x,j,out,bytes,parent,rank,book,live,received,p,report⟩)

theorem receive_clock_refused {memory sdk root h i s parent path input}
    (current : LiveAt memory sdk root h i s) (parentAt : RetainedAt h i parent path)
    (size : input.raw.size ≤ Zcash.Types.maxBlockBytes) (unrepresentable : 2^64 ≤ input.receivedAt) :
    At (receive h parent input) s (fun out t => out = .error (.malformed .caller "receipt time") ∧
      LiveAt memory sdk root h i t) := by
  obtain ⟨live,cell,coordinates,session,controller⟩ := current.storage
  unfold receive
  refine (withLive_at cell session ?_).weaken (by rintro _ _ ⟨_,_,cert⟩; exact cert)
  intro u locked ready
  obtain ⟨v,key,transfer⟩ := memory.sameKey (handleKey h) ready
  have same : ((handleKey h).ptrEq ((historical% Retained.key) parent) : IO Bool) u = .ok true v := by
    rw [parentAt.key]
    exact lifted key
  apply bind_at same
  simp only [↓reduceIte,Nat.not_lt_of_ge size,unrepresentable]
  exact At.pure ⟨⟨memory.held_of transfer locked,.keep⟩,fun _ stored _ => ⟨rfl,
    ⟨⟨live,stored,coordinates,session,controller⟩,current.selection,current.registry⟩⟩⟩

def HandleSpent (memory : Memory) (h : Handle) (s : World) : Prop :=
  memory.cell (handleCell h) none s

def CutSpent (memory : Memory) (cut : CheckedCut) (s : World) : Prop :=
  memory.cell (cutCell cut) none s

/-- A spent capability retains its public identity; its reference and lock
are not exposed to a client of the inventory. -/
inductive SpentCapability where
  | handle (h : Handle)
  | cut (cut : CheckedCut)

private def SpentCapability.cell : SpentCapability → Std.Mutex (Option RawLive)
  | .handle h => handleCell h
  | .cut c => cutCell c

abbrev SpentInventory := List SpentCapability

def SpentInventory.Holds (inventory : SpentInventory) (memory : Memory) (s : World) : Prop :=
  memory.Spent (inventory.map SpentCapability.cell) s

def SpentInventory.scope (inventory : SpentInventory) (memory : Memory) (laws : memory.FrameLaws) : Memory :=
  memory.withFrame laws (inventory.map SpentCapability.cell)

theorem SpentInventory.Holds.empty {memory : Memory} {s : World} :
    SpentInventory.Holds [] memory s := by
  intro _ member
  simp at member

theorem SpentInventory.Holds.frame {inventory memory s t}
    (inventoryAt : SpentInventory.Holds inventory memory s) (same : memory.unchanged s t) :
    SpentInventory.Holds inventory memory t :=
  Store.Spent.transport inventoryAt same

theorem SpentInventory.Holds.handle {inventory memory s h}
    (inventoryAt : SpentInventory.Holds inventory memory s) (member : SpentCapability.handle h ∈ inventory) :
    HandleSpent memory h s :=
  inventoryAt _ (List.mem_map_of_mem (f := SpentCapability.cell) member)

theorem SpentInventory.Holds.cut {inventory memory s cut}
    (inventoryAt : SpentInventory.Holds inventory memory s) (member : SpentCapability.cut cut ∈ inventory) :
    CutSpent memory cut s :=
  inventoryAt _ (List.mem_map_of_mem (f := SpentCapability.cell) member)

theorem SpentInventory.Holds.pushHandle {inventory memory s h}
    (inventoryAt : SpentInventory.Holds inventory memory s) (spent : HandleSpent memory h s) :
    SpentInventory.Holds (.handle h :: inventory) memory s := by
  intro m member
  change m ∈ SpentCapability.cell (.handle h) :: _ at member
  rcases List.mem_cons.mp member with rfl | earlier
  · exact spent
  · exact inventoryAt m earlier

theorem SpentInventory.Holds.pushCut {inventory memory s cut}
    (inventoryAt : SpentInventory.Holds inventory memory s) (spent : CutSpent memory cut s) :
    SpentInventory.Holds (.cut cut :: inventory) memory s := by
  intro m member
  change m ∈ SpentCapability.cell (.cut cut) :: _ at member
  rcases List.mem_cons.mp member with rfl | earlier
  · exact spent
  · exact inventoryAt m earlier

theorem LiveAt.inInventory {memory sdk root h i s inventory} {laws : memory.FrameLaws}
    (liveAt : LiveAt memory sdk root h i s) (inventoryAt : SpentInventory.Holds inventory memory s) :
    LiveAt (inventory.scope memory laws) sdk root h i s := by
  obtain ⟨live,stored,selected⟩ := liveAt.storage
  exact ⟨⟨live,Store.scoped_live stored inventoryAt,selected⟩,liveAt.selection,liveAt.registry⟩

theorem LiveAt.outInventory {memory sdk root h i s inventory} {laws : memory.FrameLaws}
    (liveAt : LiveAt (SpentInventory.scope inventory memory laws) sdk root h i s) :
    LiveAt memory sdk root h i s ∧ inventory.Holds memory s := by
  obtain ⟨live,stored,selected⟩ := liveAt.storage
  exact ⟨⟨⟨live,stored.1,selected⟩,liveAt.selection,liveAt.registry⟩,stored.2.1⟩

/-- Snapshot of the same checked collection in the linear cut's mutex.
An outstanding nomination is deliberately absent. -/
structure CutAt (memory : Memory) (sdk : Deployment) (root : State)
    (cut : CheckedCut) (i : Index) (s : World) : Prop where
  private mk ::
  storage : ∃ live, memory.cell (cutCell cut) (some live) s ∧ SelectedAt i live
  selection : Nonempty (BranchProbe.LocalSource.StartupSelection sdk i.provider)
  registry : Registry sdk root i
  noTicket : i.run.saved = none

theorem CutAt.inInventory {memory sdk root cut i s inventory} {laws : memory.FrameLaws}
    (checked : CutAt memory sdk root cut i s) (inventoryAt : SpentInventory.Holds inventory memory s) :
    CutAt (inventory.scope memory laws) sdk root cut i s := by
  obtain ⟨live,stored,selected⟩ := checked.storage
  exact ⟨⟨live,Store.scoped_live stored inventoryAt,selected⟩,checked.selection,checked.registry,checked.noTicket⟩

theorem CutAt.outInventory {memory sdk root cut i s inventory} {laws : memory.FrameLaws}
    (checked : CutAt (SpentInventory.scope inventory memory laws) sdk root cut i s) :
    CutAt memory sdk root cut i s ∧ inventory.Holds memory s := by
  obtain ⟨live,stored,selected⟩ := checked.storage
  exact ⟨⟨⟨live,stored.1,selected⟩,checked.selection,checked.registry,checked.noTicket⟩,stored.2.1⟩

/-- The actual transfer clears the old handle's cell, preserving all the
represented ranks, exact old records and the next invocation in the checked cut. -/
theorem checkpoint_complete {memory sdk root h i s} (current : LiveAt memory sdk root h i s) :
    At (checkpoint h) s (fun out t => ∃ cut j,
      out = .ok cut ∧ j.book = i.book ∧ j.rank = i.rank ∧ j.provider = i.provider ∧
      CutAt memory sdk root cut j t ∧ HandleSpent memory h t ∧
        j.observation = i.observation ∧ j.sink = i.sink ∧ j.invocation = i.invocation) := by
  obtain ⟨live,cell,coordinates,session,controller⟩ := current.storage
  obtain ⟨u,v,lock,read,owns,ready⟩ := memory.enter cell
  let next : SelectionProbe.Session := ⟨i.book,none⟩
  let actor := {RawLive.actor live with selection := some next}
  let after := RawLive.mk (RawLive.provider live) actor (RawLive.rank live) (RawLive.invocation live)
    (RawLive.nomination live) (RawLive.sink live) (RawLive.last live)
  obtain ⟨m,w,created,stored,frame,fresh⟩ := Store.new_at ready after
    (memory.advance (memory.admitted cell) (.transfer i.run session))
  obtain ⟨x,t,clear,unlock,spent,_,preserve⟩ := memory.leave cell
    (memory.held_of frame owns) none (by simp)
  let cut := (historical% CheckedCut.mk) m
  have kept : memory.cell (cutCell cut) (some after) t :=
    preserve (fresh (handleCell h).mutex owns) stored
  have pEq : RawLive.provider live = i.provider := (congrArg Index.provider coordinates).symm
  have rEq : RawLive.rank live = i.rank := (congrArg Index.rank coordinates).symm
  refine ⟨.ok cut,t,?_,cut,indexOf after next,rfl,rfl,rEq,pEq,
    ⟨⟨after,kept,rfl,rfl,controller⟩,?_,?_,rfl⟩,spent,?_,
    (congrArg Index.sink coordinates).symm,(congrArg Index.invocation coordinates).symm⟩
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
  · refine ⟨current.registry.invariant,current.registry.work,?_,?_,current.registry.bounded,
      current.registry.unique,current.registry.noticeRanks⟩
    · simpa only [indexOf,show after.provider = RawLive.provider live from rfl,pEq] using current.registry.active
    · intro tip mem
      simpa only [indexOf,show after.provider = RawLive.provider live from rfl,pEq] using current.registry.tips tip mem
  · have eq : i.observation = (historical% observation) live i.book := by
      exact (congrArg Index.observation coordinates).trans (indexObservation live i.run)
    rw [eq]
    rfl

/-- Freshness only at the allocation reached by opening this cut now.
An allocation made earlier (including the one that issued `old`) imposes
no obligation, even if the same mutex was held at the time. -/
def ReopenKeySupply (memory : Memory) (cut : CheckedCut) (entry : World) (old : Handle) : Prop :=
  ∀ t live s key u, (cutCell cut).mutex.lock entry = .mk () t →
    ((mutexRef (cutCell cut)).get : BaseIO (Option RawLive)) t = .mk (some live) s →
    memory.held (cutCell cut).mutex s → memory.available s →
    IO.mkRef () s = .mk key u → key ≠ handleKey old

def SeparateOwners (new old : Handle) : Prop :=
  handleKey new ≠ handleKey old

/-- The actual reopened handle owns the same certified index, with a new
key. In particular subsequent proofs compose with `retained_complete` and
the usual receive/validate path rather than assuming a reconstructed book. -/
theorem openCut_complete {memory sdk root cut i s} (checked : CutAt memory sdk root cut i s) :
    At (openCut cut) s (fun out t => ∃ h,
      out = .ok h ∧ LiveAt memory sdk root h i t ∧ CutSpent memory cut t ∧
      ∀ old, ReopenKeySupply memory cut s old → SeparateOwners h old) := by
  obtain ⟨live,cell,selected⟩ := checked.storage
  obtain ⟨u,v,lock,read,owns,ready⟩ := memory.enter cell
  obtain ⟨h,w,opened,stored,frame,fresh,keyWorld,keyAt⟩ := newHandle_at ready live (memory.admitted cell)
  obtain ⟨x,t,clear,unlock,spent,_,preserve⟩ := memory.leave cell (memory.held_of frame owns) none (by simp)
  refine ⟨.ok h,t,?_,h,rfl,⟨⟨live,preserve (fresh _ owns) stored,selected⟩,checked.selection,checked.registry⟩,
    spent,fun _ distinct => distinct u live v _ keyWorld lock read owns ready keyAt⟩
  unfold openCut
  rw [mutexAtomic]
  apply finallyIO _ (lifted unlock)
  have readIO : ((mutexRef (cutCell cut)).get : IO (Option RawLive)) u = .ok (some live) v := lifted read
  have clearIO : ((mutexRef (cutCell cut)).set none : IO Unit) w = .ok () x := lifted clear
  change ((liftM (cutCell cut).mutex.lock : IO Unit) >>= _) s = _
  simp only [bindIO, EST.bind, lifted lock, atomicBind, atomicGet, readIO, atomicLift, opened,
    atomicSet, clearIO, atomicPure, pureIO]

/-- Checkpoint retires the handle and extends, rather than replaces, the
frame. The same allocation and release witnesses construct the checked cut. -/
theorem checkpoint_framed {memory sdk root h i s inventory} (laws : memory.FrameLaws)
    (current : LiveAt memory sdk root h i s) (inventoryAt : SpentInventory.Holds inventory memory s) :
    At (checkpoint h) s (fun out t => ∃ cut j,
      out = .ok cut ∧ j.book = i.book ∧ j.rank = i.rank ∧ j.provider = i.provider ∧
      CutAt memory sdk root cut j t ∧ SpentInventory.Holds (.handle h :: inventory) memory t ∧
      j.observation = i.observation ∧ j.sink = i.sink ∧ j.invocation = i.invocation) := by
  refine (checkpoint_complete (current.inInventory (laws := laws) inventoryAt)).weaken ?_
  rintro _ _ ⟨cut,j,out,book,rank,provider,checked,spent,observation,sink,invocation⟩
  obtain ⟨checked,framed⟩ := checked.outInventory
  exact ⟨cut,j,out,book,rank,provider,checked,framed.pushHandle spent.1,observation,sink,invocation⟩

/-- Reopen consumes the cut and preserves the earlier retired cells, even
when they belonged to a different handle than the one about to be issued. -/
theorem openCut_framed {memory sdk root cut i s inventory} (laws : memory.FrameLaws)
    (checked : CutAt memory sdk root cut i s) (inventoryAt : SpentInventory.Holds inventory memory s) :
    At (openCut cut) s (fun out t => ∃ h,
      out = .ok h ∧ LiveAt memory sdk root h i t ∧
      SpentInventory.Holds (.cut cut :: inventory) memory t ∧
      ∀ old, ReopenKeySupply memory cut s old → SeparateOwners h old) := by
  refine (openCut_complete (checked.inInventory (laws := laws) inventoryAt)).weaken ?_
  rintro _ _ ⟨h,out,live,spent,fresh⟩
  obtain ⟨live,framed⟩ := live.outInventory
  exact ⟨h,out,live,framed.pushCut spent.1,
    fun old distinct => fresh old (fun _ _ _ _ _ lock read locked available =>
      distinct _ _ _ _ _ lock read locked.1 available.1)⟩

/-- The consumed cut cannot allocate another owner. The unlock operates
on the already empty cell and does not change it. -/
theorem openCut_spent {memory cut s} (spent : CutSpent memory cut s)
    (release : ∀ u, memory.held (cutCell cut).mutex u →
      ∃ t, (cutCell cut).mutex.unlock u = .mk () t ∧ CutSpent memory cut t) :
    At (openCut cut) s (fun out t => out = .error .closed ∧ CutSpent memory cut t) := by
  obtain ⟨v,u,lock,read,owns,_⟩ := memory.enter spent
  obtain ⟨t,unlock,empty⟩ := release u owns
  refine ⟨.error .closed,t,?_,rfl,empty⟩
  unfold openCut
  rw [mutexAtomic]
  apply finallyIO _ (lifted unlock)
  have readIO : ((mutexRef (cutCell cut)).get : IO (Option RawLive)) v = .ok none u := lifted read
  change ((liftM (cutCell cut).mutex.lock : IO Unit) >>= _) s = _
  simp only [bindIO,EST.bind,lifted lock,atomicBind,atomicGet,readIO,atomicPure,pureIO]

/-- Native pointer inequality is checked before performing rewind. It is
about ownership, not the age or validity of the target occurrence. -/
def ForeignRetained (memory : Memory) (h : Handle) (target : Retained) : Prop :=
  ∀ u, memory.available u → ∃ v,
    ((handleKey h).ptrEq ((historical% Retained.key) target) : BaseIO Bool) u = .mk false v ∧
    memory.unchanged u v

theorem ForeignRetained.ofSeparateOwners {memory h old i target path}
    (different : SeparateOwners h old) (capability : RetainedAt old i target path) :
    ForeignRetained memory h target := by
  intro u ready
  rw [capability.key]
  exact memory.differentKey different ready

theorem rewind_foreign {memory sdk root h i s target} (current : LiveAt memory sdk root h i s)
    (foreign : ForeignRetained memory h target) :
    At (rewind h target) s (fun out t => out = .error .stale ∧ LiveAt memory sdk root h i t) := by
  obtain ⟨live,cell,coordinates,session,controller⟩ := current.storage
  unfold rewind
  refine (withLive_at cell session ?_).weaken (by rintro _ _ ⟨_,_,cert⟩; exact cert)
  intro u locked ready
  obtain ⟨v,other,transfer⟩ := foreign u ready
  apply bind_at (lifted other)
  exact At.pure ⟨⟨memory.held_of transfer locked,.keep⟩,fun _ stored _ => ⟨rfl,
    ⟨⟨live,stored,coordinates,session,controller⟩,current.selection,current.registry⟩⟩⟩

theorem install_stale_without_nomination {memory sdk root h i s} (current : LiveAt memory sdk root h i s)
    (empty : i.run.saved = none) (ticket : Ticket) (budget : Option Nat := none) :
    At (install h ticket budget) s (fun out t => out = .error .stale ∧ LiveAt memory sdk root h i t) := by
  obtain ⟨live,cell,coordinates,session,controller⟩ := current.storage
  unfold install
  refine (withLive_at cell session ?_).weaken (by rintro _ _ ⟨_,_,cert⟩; exact cert)
  intro u locked _
  rw [empty]
  exact At.pure ⟨⟨locked,.keep⟩,fun _ stored _ => ⟨rfl,
    ⟨⟨live,stored,coordinates,session,controller⟩,current.selection,current.registry⟩⟩⟩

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

theorem install_foreign {memory sdk root h old i j s ticket winner}
    (current : LiveAt memory sdk root h j s)
    (different : SeparateOwners h old) (prior : NominatedAt old i ticket winner)
    (budget : Option Nat := none) :
    At (install h ticket budget) s (fun out t => out = .error .stale ∧ LiveAt memory sdk root h j t) := by
  obtain ⟨live,cell,coordinates,session,controller⟩ := current.storage
  unfold install
  refine (withLive_at cell session ?_).weaken (by rintro _ _ ⟨_,_,cert⟩; exact cert)
  intro u locked ready
  have preserve : ∀ w, memory.cell (handleCell h) (some live) w → LiveAt memory sdk root h j w :=
    fun _ stored => ⟨⟨live,stored,coordinates,session,controller⟩,current.selection,current.registry⟩
  cases saved : j.run.saved with
  | none => exact At.pure ⟨⟨locked,.keep⟩,fun w stored _ => ⟨rfl,preserve w stored⟩⟩
  | some key =>
    obtain ⟨v,other,transfer⟩ := memory.differentKey different ready
    have ptr : ((handleKey h).ptrEq ((historical% Ticket.key) ticket) : IO Bool) u = .ok false v := by
      rw [prior.owner]; exact lifted other
    apply bind_at ptr
    simp only [Bool.false_and,Bool.false_eq_true,↓reduceIte]
    exact At.pure ⟨⟨memory.held_of transfer locked,.keep⟩,fun w stored _ => ⟨rfl,preserve w stored⟩⟩

theorem nominate_complete_coordinates {memory sdk root h i s}
    (current : LiveAt memory sdk root h i s) (policy : SelectionReady i)
    (storage : DecisionStorage memory s h i .plan (nominationDecision i))
    (finalize : Finalize memory s h i .plan) :
    At (nominate h) s (fun out t => ∃ ticket j winner,
      out = .ok ticket ∧ j.book = i.book ∧ LiveAt memory sdk root h j t ∧
        NominatedAt h j ticket winner ∧
        Selection.Greatest i.book.tips i.book.limits i.book.current.active winner ∧
        j.rank = i.rank ∧ j.nomination = i.invocation ∧ ∃ delivery, ReportedAt i j .plan false 0 delivery) := by
  obtain ⟨live,cell,coordinates,session,controller⟩ := current.storage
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
    NominatedAt h j actual winner ∧ Selection.Greatest i.book.tips i.book.limits i.book.current.active winner ∧
    j.rank = i.rank ∧ j.nomination = i.invocation ∧ ∃ delivery, ReportedAt i j .plan false 0 delivery
  change At _ s post
  unfold nominate
  refine (withLive_entry (post := fun out _ t => post out t) cell session ?_).weaken ?_
  · intro u lock ready
    unfoldHistorical checked
    let meaning := fun (pair : RawLive × Except Error Ticket) =>
        ∃ j, pair.2 = .ok ticket ∧ j.provider = i.provider ∧ SelectedAt j pair.1 ∧
        j.book = i.book ∧ Registry sdk root j ∧ NominatedAt h j ticket winner ∧
        j.rank = i.rank ∧ j.nomination = i.invocation ∧ ∃ delivery, ReportedAt i j .plan false 0 delivery
    have ran := perform_at (m := (handleCell h).mutex) (post := meaning) ready controller (command := .plan)
      (answer := fun _ selected step saved _ =>
        if saved then do
          let some issued := selected.saved | throw (refusal step.status)
          return (historical% Ticket.mk) (handleKey h) (RawLive.invocation live) issued.generation
            issued.revision issued.rank issued.ancestor (SelectionProbe.publishAllowance selected.book issued none)
        else .error (.operational .spool "mandatory spool"))
      (fun spool failed ctx t started => ?_)
    · refine ran.weaken ?_
      rintro ⟨after,out⟩ _ ⟨held,j,ret,pEq,selected,unchanged,registry,entered,rank,issued,report⟩
      exact ⟨held,fun _ stored _ => ⟨ticket,j,winner,ret,unchanged,
        ⟨⟨after,stored,selected⟩,pEq.symm ▸ current.selection,registry⟩,entered,best,rank,issued,report⟩⟩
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
      obtain ⟨w,sealed⟩ := seal_decision (decision ▸ storage) lock.direct physical executed required
      obtain ⟨output,service⟩ := finalize u spool failed ctx t
        (SelectedLock.direct cell ⟨coordinates,session,controller⟩ lock) physical (step,true) w sealed
      let after := finishCommand live .plan ctx step true output
      let j := indexOf after next
      have coords := finishCoordinates (command := .plan) (context := ctx) (output := output)
        (acknowledgedSelection (live := live) (show step.next = some next from rfl))
      have pEq : j.provider = i.provider := provider.symm
      have report := finishReported (show SelectedAt i live from ⟨coordinates,session,controller⟩)
        coords op (congrArg AttemptContext.invocation operation)
      refine ⟨(step,true),w,?_,output,service,next,rfl,j,rfl,pEq,coords,rfl,?_,?_,
        (congrArg Index.rank coordinates).symm,invocation.symm,outputDelivery output,report⟩
      · simpa only [provider] using sealed
      · refine ⟨current.registry.invariant,current.registry.work,?_,?_,current.registry.bounded,
          current.registry.unique,current.registry.noticeRanks⟩
        · change CheckedPath sdk j.provider root i.book.current.active
          rw [pEq]
          exact current.registry.active
        · intro tip mem
          rw [pEq]
          exact current.registry.tips tip mem
      · exact ⟨chosen,rfl,rfl,rfl,rfl,rfl,rfl,rfl,allowance⟩
  · rintro _ _ ⟨_,_,cert⟩
    exact cert

theorem nominate_complete {memory sdk root h i s}
    (current : LiveAt memory sdk root h i s) (policy : SelectionReady i)
    (storage : DecisionStorage memory s h i .plan (nominationDecision i))
    (finalize : Finalize memory s h i .plan) :
    At (nominate h) s (fun out t => ∃ ticket j winner,
      out = .ok ticket ∧ j.book = i.book ∧ LiveAt memory sdk root h j t ∧
        NominatedAt h j ticket winner ∧
        Selection.Greatest i.book.tips i.book.limits i.book.current.active winner) :=
  (nominate_complete_coordinates current policy storage finalize).weaken
    (by rintro _ _ ⟨ticket,j,winner,out,book,live,nomination,greatest,_⟩
        exact ⟨ticket,j,winner,out,book,live,nomination,greatest⟩)

set_option maxHeartbeats 600000 in
/-- An empty or policy-ineligible comparison preserves the book and clears
the outstanding nomination. The failure is about this retained eligible
set, not about the consensus validity of an unseen or otherwise valid block. -/
theorem nominate_refused_coordinates {memory sdk root h i s status}
    (current : LiveAt memory sdk root h i s) (policy : Selection.plan i.book = .error status)
    (storage : DecisionStorage memory s h i .plan (nominationDecision i))
    (finalize : Finalize memory s h i .plan) :
    At (nominate h) s (fun out t => ∃ j,
      out = .error (refusal status) ∧ LiveAt memory sdk root h j t ∧
        j.book = i.book ∧ j.run.saved = none ∧ Retains i j ∧
        ∃ delivery, ReportedAt i j .plan false 0 delivery) := by
  obtain ⟨live,cell,coordinates,session,controller⟩ := current.storage
  have old : SelectedAt i live := ⟨coordinates,session,controller⟩
  let next : SelectionProbe.Session := ⟨i.book,none⟩
  let step : SelectionProbe.Transition := ⟨some next,status,none,0,false,none⟩
  have decision : nominationDecision i = step := by simp [nominationDecision,policy,step,next]
  let post := fun (out : Except Error Ticket) (t : World) => ∃ j,
    out = .error (refusal status) ∧ LiveAt memory sdk root h j t ∧
      j.book = i.book ∧ j.run.saved = none ∧ Retains i j ∧ ∃ delivery, ReportedAt i j .plan false 0 delivery
  change At _ s post
  unfold nominate
  refine (withLive_entry (post := fun out _ t => post out t) cell session ?_).weaken ?_
  · intro u lock ready
    unfoldHistorical checked
    let meaning := fun (pair : RawLive × Except Error Ticket) => ∃ j,
      pair.2 = .error (refusal status) ∧ SelectedAt j pair.1 ∧ Retains i j ∧
        j.book = i.book ∧ j.run.saved = none ∧ ∃ delivery, ReportedAt i j .plan false 0 delivery
    have ran := perform_at (m := (handleCell h).mutex) (post := meaning) ready controller
      (command := .plan)
      (answer := fun _ selected step saved _ =>
        if saved then do
          let some issued := selected.saved | throw (refusal step.status)
          return (historical% Ticket.mk) (handleKey h) (RawLive.invocation live) issued.generation
            issued.revision issued.rank issued.ancestor (SelectionProbe.publishAllowance selected.book issued none)
        else .error (.operational .spool "mandatory spool"))
      (fun spool failed ctx t started => ?_)
    · refine ran.weaken ?_
      rintro ⟨after,out⟩ _ ⟨held,j,ret,index,kept,book,noneSaved,report⟩
      exact ⟨held,fun _ stored _ => ⟨j,ret,⟨⟨after,stored,index⟩,
        kept.provider.symm ▸ current.selection,current.registry.ofRetains kept⟩,book,noneSaved,kept,report⟩⟩
    · have provider : i.provider = RawLive.provider live := congrArg Index.provider coordinates
      have invocation : i.invocation = RawLive.invocation live := congrArg Index.invocation coordinates
      have physical : Started u i.provider i.invocation [i.generation,i.revision] .plan spool failed ctx t := by
        simpa only [provider,invocation] using started
      have executed : TypedSelection.execute i.provider ctx spool failed i.run .plan t = .ok step t := by
        simp [TypedSelection.execute,SelectionProbe.perform,policy,step,next,pureIO]
      obtain ⟨_,_,_,_,_,_,contextEq⟩ := physical.allocated
      have op : ctx.operation = some "workPlan" := congrArg AttemptContext.operation contextEq
      have required : ∃ row, selectionEvidence i.book.current (some i.run) ctx.operation
          (historicalOutcome ctx.invocation ctx.owner ctx.operation) step = some row := by
        simp [op,selectionEvidence]
      obtain ⟨v,sealed⟩ := seal_decision (decision ▸ storage) lock.direct physical executed required
      obtain ⟨output,service⟩ := finalize u spool failed ctx t
        (SelectedLock.direct cell old lock) physical (step,true) v sealed
      let after := finishCommand live .plan ctx step true output
      let j := indexOf after next
      have index := finishCoordinates (command := .plan) (context := ctx) (output := output)
        (acknowledgedSelection (live := live) (show step.next = some next from rfl))
      have kept : Retains i j := ⟨provider.symm,rfl,rfl,rfl,rfl,(congrArg Index.rank coordinates).symm⟩
      have report := finishReported old index op (congrArg AttemptContext.invocation contextEq)
      refine ⟨(step,true),v,?_,output,service,next,rfl,j,rfl,index,kept,rfl,rfl,outputDelivery output,report⟩
      simpa only [provider] using sealed
  · rintro _ _ ⟨_,_,cert⟩
    exact cert

theorem nominate_refused {memory sdk root h i s status}
    (current : LiveAt memory sdk root h i s) (policy : Selection.plan i.book = .error status)
    (storage : DecisionStorage memory s h i .plan (nominationDecision i))
    (finalize : Finalize memory s h i .plan) :
    At (nominate h) s (fun out t => ∃ j,
      out = .error (refusal status) ∧ LiveAt memory sdk root h j t ∧
        j.book = i.book ∧ j.run.saved = none ∧
        ∃ delivery, ReportedAt i j .plan false 0 delivery) :=
  (nominate_refused_coordinates current policy storage finalize).weaken
    (by rintro _ _ ⟨j,out,live,book,saved,_,report⟩; exact ⟨j,out,live,book,saved,report⟩)

end Zcash.Validator.Historical.Proofs
