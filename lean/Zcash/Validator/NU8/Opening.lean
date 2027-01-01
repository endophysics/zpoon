module

public import Zcash.Validator.NU8.OpeningAccess
import all Zcash.Validator.NU8.OpeningAccess
public import Zcash.Runtime.NU8SourceOpeningCore
public import Zcash.Runtime.NU8SourceSupplyStartup
import all Zcash.Validator.NU8Core
import all Zcash.Runtime.NU8SourceOpeningCore
import all Zcash.Runtime.NU8Prefix
import all Zcash.Runtime.NU8Acceptance
import all Zcash.Runtime.NU8BatchOwner
import all Zcash.Runtime.NU8PolicyProviders
import all Zcash.Runtime.V7PQDriver
import all Zcash.Runtime.Historical.NoteTree
import all Zcash.Runtime.Historical.History
import all Zcash.Runtime.Historical.ScriptBackend
import all Std.Sync.Mutex
import all Init.System.IO
import all Init.System.ST
import all Init.Control.StateRef

@[expose] public section

namespace Zcash.Validator.NU8.Opening

open Zcash.Chain.Historical
open Zcash.Chain.Historical.Selection (Notice AttemptFor)
open Zcash.Experimental.NU8
open Zcash.Experimental.NU8.Selection
open Zcash.Runtime Zcash.Runtime.Historical Zcash.Runtime.NU8Capacity
open Zcash.Runtime.NU8SourceOpening (DeploymentSource ProviderProfile)
open BranchProbe.RawLocalOpening (KeySource)
open Zcash.Validation.Historical hiding State
open Zcash.Validator.NU8Core

/-- Only primitive operating effects are supplied by the host. The mutex
law describes a creation and read on the mutex actually returned by the
allocation. The executable read is required only after the actual path
lookup, and is used by the existing local PQ build identification code. -/
structure GenesisHost (live : World → Prop) where
  allocate : ∀ {α : Type} (value : α) s, live s →
    At (IO.mkRef value : IO (IO.Ref α)) s (fun _ t => live t)
  mutex : ∀ {α : Type} (value : α) s, live s →
    At (Std.Mutex.new value : IO _) s (fun cell t => live t ∧ CellObserved cell value t)
  appPath : ∀ s, live s → At IO.appPath s (fun _ t => live t)
  executable : ∀ s path t, IO.appPath s = .ok path t → live t →
    At (IO.FS.readBinFile path) t (fun _ u => live u)
  random : ∀ s, live s → At (IO.getRandomBytes 8) s (fun _ t => live t)
  batchLock : ∀ {session} {options : NU8BatchOwner.Options} {s u}
    {cell : Std.Mutex (NU8BatchOwner.State session options.cap)},
    (Std.Mutex.new (NU8BatchOwner.State.initial session options.cap options.mode) : IO _) s = .ok cell u →
    live u → ∃ t, live t ∧ ReadAccess cell (NU8BatchOwner.State.initial session options.cap options.mode) u t
  batchWrite : ∀ {session} {options : NU8BatchOwner.Options} {s u read}
    {cell : Std.Mutex (NU8BatchOwner.State session options.cap)},
    (Std.Mutex.new (NU8BatchOwner.State.initial session options.cap options.mode) : IO _) s = .ok cell u →
    ReadAccess cell (NU8BatchOwner.State.initial session options.cap options.mode) u read →
    ∀ value, ∃ t, CellWrite cell value read t ∧ live t
  batchUnlock : ∀ {session} {options : NU8BatchOwner.Options} {s u read written value}
    {cell : Std.Mutex (NU8BatchOwner.State session options.cap)},
    (Std.Mutex.new (NU8BatchOwner.State.initial session options.cap options.mode) : IO _) s = .ok cell u →
    ReadAccess cell (NU8BatchOwner.State.initial session options.cap options.mode) u read →
    CellWrite cell value read written →
    At (cell.mutex.unlock : IO Unit) written (fun _ t => live t)

/-- Independent representability of the optional lifetime budget. -/
def BudgetFits (c : Config) : Prop :=
  match c.batch with
  | none => c.authorization = .individual
  | some b => b.attempts ≤ 1024 ∧ (0 < b.width ∧ b.width ≤ 16) ∧ b.groupQuota ≤ 16

private theorem batchOptions_complete {c : Config} (room : BudgetFits c) :
    ∃ options, c.batchOptions = .ok options ∧ ∀ o ∈ options.toList, o.cap ≤ 1024 := by
  cases choice : c.batch with
  | none =>
    have policy : c.authorization = .individual := by simpa [BudgetFits,choice] using room
    exact ⟨none,by simp [NU8Core.Config.batchOptions,choice,policy,pure,Except.pure],by simp⟩
  | some b =>
    obtain ⟨cap,width,quota⟩ : b.attempts ≤ 1024 ∧ (0 < b.width ∧ b.width ≤ 16) ∧ b.groupQuota ≤ 16 :=
      by simpa [BudgetFits,choice] using room
    refine ⟨some ⟨b.attempts,⟨b.width,width⟩,⟨b.groupQuota,quota⟩,c.authorization.mode.getD .strict⟩,?_,?_⟩
    · simp [NU8Core.Config.batchOptions,choice,cap,width,quota,pure,Except.pure]
    · intro o mem
      simp only [Option.toList_some,List.mem_singleton] at mem
      subst o
      exact cap

private theorem checkedGenesis {sdk c raw}
    (deployment : DeploymentSource sdk c.profile raw c.legacyH600 (some 0))
    (execution : c.execution = .local sdk) :
    ∃ opening, NU8Core.openCheckedGenesis c raw = .ok opening ∧
      opening.admission = deployment.admission ∧
      LocalHeader.GenesisSource deployment.deployment raw opening.initial := by
  obtain ⟨check,supported⟩ : ∃ checked, NU8Prefix.checkLocalReplay c.execution deployment.admission = .ok checked :=
    execution.symm ▸ deployment.supported
  obtain ⟨genesis,initialized,source⟩ := LocalHeader.initializeGenesis_complete deployment.genesis.genesis
  obtain ⟨_,_,_,_,_,origin,_⟩ := source.original
  have initialized' : NU8Prefix.localGenesis deployment.admission raw = .ok genesis := initialized
  refine ⟨⟨deployment.admission,check.down,genesis⟩,?_,rfl,source⟩
  simp [NU8Core.openCheckedGenesis,deployment.genesis.genesis.size,deployment.admittedTyped,supported,initialized',origin.1,Except.mapError,
    bind,Except.bind,pure,Except.pure]
  rfl

private theorem localReplay {sdk} {c : Config} {live budget monitor s check}
    (opening : NU8Prefix.LocalReplayOpening c.execution) (execution : c.execution = .local sdk)
    (keys : KeySource) (host : GenesisHost live) (alive : live s) :
    let startup : ExecutionConfig.Startup := ⟨c.execution,"",""⟩
    let options := NU8Acceptance.localWorkerOptions startup check none 0 budget c.legacyH600
    At (NU8Acceptance.prepareSelectedReplay options.authorization opening (some monitor)) s
      (fun setup t => live t ∧ setup.initial = opening.initial ∧ ProviderProfile setup.providers sdk keys) := by
  let startup : ExecutionConfig.Startup := ⟨c.execution,"",""⟩
  have config : startup.config = .local sdk := execution
  dsimp only
  unfold NU8Acceptance.prepareSelectedReplay
  have g := NU8SourceOpening.initGroth (check := check) (workers := none)
    (frames := 0) (batch := budget) (overlay := c.legacyH600) keys config s
  have k := NU8SourceOpening.initSapling (check := check) (workers := none)
    (frames := 0) (batch := budget) (overlay := c.legacyH600) keys config s
  have p := NU8SourceOpening.initPhgr keys config s
  have signature : some c.execution.signatureMode = some (.standalone sdk) :=
    congrArg (fun e => some e.signatureMode) execution
  have alloc : At (NU8Prefix.prepareLocalReplay opening (some monitor) keys.sapling
      (.standalone keys.groth16) (.standalone keys.phgr)) s
      (fun setup t => live t ∧ setup.initial = opening.initial ∧ ProviderProfile setup.providers sdk keys) := by
    unfold NU8Prefix.prepareLocalReplay NU8Prefix.allocateLocalReplayProviders
      History.Backend.create NoteTree.Backend.createLocal
    simp only [NU8AttemptCapacity.io_bind_assoc,NU8AttemptCapacity.io_pure_bind]
    repeat' (first
      | (apply (host.allocate _ _ (by assumption)).bind; intro _ _ _)
      | (apply At.pure; exact ⟨by assumption,rfl,⟨congrArg some execution,rfl,rfl,rfl,
          congrArg (fun c => c.authorization.state) execution,signature,rfl,rfl,rfl⟩⟩))
  obtain ⟨setup,t,ran,found⟩ := alloc
  exact ⟨setup,t,bind_run g (bind_run k (bind_run p ran)),found⟩

private theorem localScripts {live} (host : GenesisHost live) {s} (alive : live s) :
    At NU8PolicyProviders.setupLocal s (fun _ t => live t) := by
  unfold NU8PolicyProviders.setupLocal ScriptBackend.Backend.create V7PQ.fullLocalMode
  simp only [NU8AttemptCapacity.io_bind_assoc,NU8AttemptCapacity.io_pure_bind]
  apply (host.allocate _ _ alive).bind
  intro _ _ alive
  apply (host.allocate _ _ alive).bind
  intro _ u alive
  obtain ⟨path,t,reached,ready⟩ := host.appPath u alive
  apply At.bind (p := fun p' t' => p' = path ∧ t' = t) ⟨path,t,reached,rfl,rfl⟩
  rintro selected finish ⟨samePath,sameWorld⟩
  subst selected finish
  exact (host.executable u path t reached ready).bind (fun _ _ done => At.pure done)

private theorem modernSetup {c : Config} {startup paths keys budget monitor batch live s check}
    (host : GenesisHost live) (alive : live s) :
    let options := NU8Acceptance.localWorkerOptions startup check none 0 budget c.legacyH600
    At (NU8Acceptance.setupProviders options paths (some keys) (some monitor) batch
        #["python3","-I","-S","-B","tools/nu8_header_provider.py"] 60000
        NU8MixedShieldedWire.productionLimits NU8OldScript.maxTranscriptBytes) s
      (fun p t => live t ∧ p.batch = batch ∧
        ∃ profile : NU8SourceSupply.LocalProfile p check,
          profile.keys = keys ∧ p.workers = none) := by
  dsimp only
  have made : At (NU8Acceptance.setupProviders
      (NU8Acceptance.localWorkerOptions startup check none 0 budget c.legacyH600)
      paths (some keys) (some monitor) batch #["python3","-I","-S","-B","tools/nu8_header_provider.py"] 60000
      NU8MixedShieldedWire.productionLimits NU8OldScript.maxTranscriptBytes) s (fun _ t => live t) := by
    simp only [NU8Acceptance.setupProviders,NU8Acceptance.localWorkerOptions,Option.isSome_some,↓reduceIte]
    apply (localScripts host alive).bind
    intro _ _ ht
    unfold NoteTree.Backend.createLocal
    simp only [NU8AttemptCapacity.io_bind_assoc,NU8AttemptCapacity.io_pure_bind]
    repeat' (first | exact At.pure (by assumption) |
      (apply (host.allocate _ _ (by assumption)).bind; intro _ _ _))
  obtain ⟨p,t,ran,ht⟩ := made
  obtain ⟨selected,keys,workers,batch,_⟩ := NU8SourceSupply.LocalProfile.installed ran
  exact ⟨p,t,ran,ht,batch,selected,keys,workers⟩

/-- An optional new lifetime owner is allocated for this exact random session
and starts on the authorization mode selected by the configuration. -/
def OwnerStarted (session : Nat) (budget : Option NU8BatchOwner.Options)
    (mode : Option Parallel.SpendBatch.Mode) (batch : Option NU8BatchOwner.Handle) : Prop :=
  match budget, batch with
  | none, none => True
  | some options, some owner =>
    owner.session = session ∧ owner.cap = options.cap ∧
    ∃ start created finish, NU8BatchOwner.create session options start = .ok owner created ∧
      NU8BatchOwner.setMode owner mode created = .ok () finish
  | _, _ => False

private theorem startBatch {live session} {budget : Option NU8BatchOwner.Options} {mode s}
    (host : GenesisHost live) (alive : live s)
    (quota : ∀ o ∈ budget.toList, o.cap ≤ 1024) :
    At (do
      let batch ← budget.mapM (NU8BatchOwner.create session)
      if let some owner := batch then NU8BatchOwner.setMode owner mode
      return batch) s (fun batch t => live t ∧ OwnerStarted session budget mode batch ∧
        ∀ owner ∈ batch.toList, owner.session = session) := by
  cases budget with
  | none => exact At.pure ⟨alive,trivial,by simp⟩
  | some options =>
    have fits := quota options (by simp)
    let initial := NU8BatchOwner.State.initial session options.cap options.mode
    obtain ⟨cell,u,alloc,hu,_⟩ := host.mutex initial s alive
    let owner : NU8BatchOwner.Handle := ⟨session,options,cell,fun n => IO.getRandomBytes n.toUSize,false⟩
    have create : NU8BatchOwner.create session options s = .ok owner u := by
      simp only [NU8BatchOwner.create,NU8BatchOwner.createWith,fits,↓reduceIte]
      exact bind_run alloc rfl
    obtain ⟨read,_,access⟩ := host.batchLock (options := options) alloc hu
    obtain ⟨written,wrote,_⟩ := host.batchWrite (options := options) alloc access (initial.setMode mode)
    obtain ⟨⟨⟩,t,unlock,ht⟩ := host.batchUnlock (options := options) alloc access wrote
    have configured : NU8BatchOwner.setMode owner mode u = .ok () t := by
      unfold NU8BatchOwner.setMode NU8BatchOwner.locked
      refine atomic_ok access ?_ unlock
      let write : IO Unit := cell.ref.set (initial.setMode mode)
      change ((write >>= fun _ => pure ()) read = _)
      exact bind_run (act := write) wrote rfl
    refine ⟨some owner,t,?_,ht,⟨rfl,rfl,s,u,t,create,configured⟩,?_⟩
    · have lifted : (Option.mapM (NU8BatchOwner.create session) (some options)) s = .ok (some owner) u :=
        bind_run create rfl
      exact bind_run lifted (bind_run configured rfl)
    · intro h mem
      simp only [Option.toList_some,List.mem_singleton] at mem
      subst h
      rfl

private theorem startBatch_then {α} (session : Nat) (budget : Option NU8BatchOwner.Options)
    (mode : Option Parallel.SpendBatch.Mode) (next : Option NU8BatchOwner.Handle → IO α) :
    (do
      let batch ← budget.mapM (NU8BatchOwner.create session)
      if let some owner := batch then NU8BatchOwner.setMode owner mode
      next batch) = ((do
      let batch ← budget.mapM (NU8BatchOwner.create session)
      if let some owner := batch then NU8BatchOwner.setMode owner mode
      return batch) >>= next) := by
  rw [NU8AttemptCapacity.io_bind_assoc]
  congr 1
  funext batch
  cases batch <;> simp only [NU8AttemptCapacity.io_bind_assoc,NU8AttemptCapacity.io_pure_bind]

private theorem cleanup_ok {α} {cleanup : IO Unit} {act : IO α} {s t a}
    (ran : act s = .ok a t) : NU8Core.cleanupOnError cleanup act s = .ok a t := by
  unfold NU8Core.cleanupOnError
  change EST.bind (BaseIO.toEIO act.toBaseIO) (fun result =>
    match result with
    | .ok value => EST.pure value
    | .error e => cleanup *> throw e) s = _
  simp only [BaseIO.toEIO,EIO.toBaseIO,EST.bind,ran,EST.pure]

private theorem newHandle_complete {live check state s} (host : GenesisHost live) (alive : live s) :
    At (NU8Core.newHandle check state) s (fun h t => live t ∧ Installed h state t) := by
  unfold NU8Core.newHandle
  apply (host.allocate () s alive).bind
  intro key t ht
  apply (host.mutex (some state) t ht).bind
  intro cell u ⟨hu,present⟩
  exact At.pure ⟨hu,present⟩

@[no_expose] def configuredBudget (c : Config) := c.batchOptions
@[no_expose] def selectedMode (c : Config) := c.authorization.mode
/-- The selected deployment and its exact original genesis. The two key
profiles are read from the one activation-capable live handle; the modern
profile inherits precisely the authenticated historical Sapling keys. -/
structure Opened {sdk} {c : Config} {raw}
    (deployment : DeploymentSource sdk c.profile raw c.legacyH600 (some 0))
    (keys : KeySource) (h : Handle check) (world : World) : Prop where
  reached : ∃ (live : Live) (genesis : Zcash.Validation.Historical.State)
      (session : Nat) (budget : Option NU8BatchOwner.Options) (batch : Option NU8BatchOwner.Handle),
    Installed h live world ∧
    LocalHeader.GenesisSource deployment.deployment raw genesis ∧
    live.session.book = start ⟨⟨genesis, []⟩, 0⟩ session c.limits ∧
    ProviderProfile live.old sdk keys ∧
    live.session.batch = batch ∧ live.modern.batch = batch ∧
    configuredBudget c = .ok budget ∧
    OwnerStarted session budget (selectedMode c) batch ∧
    (∀ owner ∈ batch.toList, owner.session = session) ∧
    ∃ modern : NU8SourceSupply.LocalProfile live.modern check,
      modern.keys = keys.sapling ∧ live.modern.workers = none


/-- The public in-memory opener admits the original deployment and genesis,
initializes only authenticated key routes, and installs the exact providers
and optional new owner. No preassembled worker state or public return is an
input, and no profile/genesis file reads are required by this API. -/
theorem openGenesis_complete {sdk c raw live s check}
    (deployment : DeploymentSource sdk c.profile raw c.legacyH600 (some 0))
    (execution : c.execution = .local sdk) (keys : KeySource)
    (room : BudgetFits c) (host : GenesisHost live) (initial : live s) :
    At (NU8Core.openGenesis check c raw) s (fun result t => live t ∧
      ∃ h, result = .ok h ∧ Opened deployment keys h t) := by
  obtain ⟨budget,budgetEq,quota⟩ := batchOptions_complete room
  obtain ⟨opening,openingEq,admission,genesis⟩ := checkedGenesis deployment execution
  unfold NU8Core.openGenesis
  simp only [budgetEq,openingEq,bind,Except.bind,pure,Except.pure]
  let startup : ExecutionConfig.Startup := ⟨c.execution,"",""⟩
  let options := NU8Acceptance.localWorkerOptions startup check none 0 budget c.legacyH600
  let paths := NU8Acceptance.localWorkerPaths startup ""
  obtain ⟨broken,u,monitor,hu⟩ := host.allocate false s initial
  let supervision : NoteTree.Supervision := {broken}
  obtain ⟨setup,v,replayed,hv,found,pins⟩ :=
    localReplay (check := check) (budget := budget) (monitor := supervision) opening execution keys host hu
  obtain ⟨bytes,w,random,hw⟩ := host.random v hv
  let session := bytes.toUInt64LE!.toNat
  obtain ⟨batch,x,allocated,hx,started,owned⟩ :=
    startBatch (session := session) (mode := c.authorization.mode) host hw quota
  obtain ⟨modern,y,providers,hy,sameBatch,chosen⟩ :=
    modernSetup (check := check) (c := c) (startup := startup) (paths := paths) (budget := budget)
      (monitor := supervision) (batch := batch) (keys := keys.sapling) host hx
  have setupModern : NU8Selection.setupSelectionProviders options paths setup.providers supervision batch x =
      .ok modern y := by
    unfold NU8Selection.setupSelectionProviders
    rw [pins.sapling]
    exact providers
  let book := start ⟨⟨setup.initial,[]⟩,0⟩ session c.limits
  let state : Live := {old := setup.providers, modern, monitor := supervision, session := {book,batch}}
  obtain ⟨h,t,opened,ht,present⟩ := newHandle_complete (check := check) (state := state) host hy
  refine ⟨.ok h,t,?_,ht,h,rfl,⟨state,setup.initial,session,budget,batch,present,found.symm ▸ genesis,rfl,pins,rfl,
    sameBatch,budgetEq,started,owned,chosen⟩⟩
  unfold NU8Core.openSelected
  -- The outer `toBaseIO` only converts a thrown operating error.
  have mapReturn {act : IO (Handle check)} (ran : act s = .ok h t) :
      ((do
        let result ← act.toBaseIO
        return result.mapError (Error.operational .io ∘ IO.Error.toString)) : IO _) s = .ok (.ok h) t := by
    change EST.bind (BaseIO.toEIO act.toBaseIO) (fun result => EST.pure
      (result.mapError (Error.operational .io ∘ IO.Error.toString))) s = _
    simp only [BaseIO.toEIO,EIO.toBaseIO,EST.bind,EST.pure,ran]
    rfl
  apply mapReturn
  refine bind_run monitor ?_
  refine bind_run replayed ?_
  apply cleanup_ok
  refine bind_run random ?_
  let next : Option NU8BatchOwner.Handle → IO (Handle check) := fun batch => do
    let modern ← NU8Selection.setupSelectionProviders options paths setup.providers supervision batch
    NU8Core.cleanupOnError (NU8Acceptance.close modern)
      (NU8Core.newHandle check {old := setup.providers,modern,monitor := supervision,session := {book,batch}})
  change ((do
    let batch ← budget.mapM (NU8BatchOwner.create session)
    if let some owner := batch then NU8BatchOwner.setMode owner c.authorization.mode
    next batch) : IO (Handle check)) w = _
  rw [startBatch_then session budget c.authorization.mode next]
  exact bind_run allocated (bind_run setupModern (cleanup_ok opened))

end Zcash.Validator.NU8.Opening
