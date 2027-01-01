module

public import Zcash.Runtime.NU8SelectedSource
public import Zcash.Runtime.NU8HistoricalSelectedProvenance
public import Zcash.Runtime.Historical.WorkerInventory
import all Zcash.Runtime.NU8SelectedSource
import all Zcash.Runtime.NU8Selection
import all Zcash.Runtime.NU8Acceptance
import all Zcash.Runtime.Report
import all Init.System.IO
import all Init.System.ST

public section

namespace Zcash.Runtime.NU8Capacity.Selection

open Zcash.Experimental.NU8.Selection Zcash.Runtime.Historical
open Zcash.Runtime.NU8Prefix
open Zcash.Validation.Historical
open Lean

def discardSpool (attempts : Report.Attempts) : IO Unit := do
  if let some (.ok (_,path)) ← attempts.file.swap none then
    try IO.FS.removeFile path catch e =>
      discard <| (IO.eprintln s!"attempt spool cleanup: {e}").toBaseIO

/-- Spool allocation for this line's attempt ledger, before it opens any
    temporary file. The concrete references stay private. -/
def AttemptSpoolOpened (attempts : Report.Attempts) (s u : World) : Prop :=
  ∃ file stats t, (IO.mkRef none : IO _) s = .ok file t ∧
    (IO.mkRef ({} : Report.AttemptStats) : IO _) t = .ok stats u ∧
    attempts = ⟨file,stats,16 * 1024 * 1024⟩

/-- Only per-line allocation and cleanup surround the exact served
publication. The endpoint receives the spool allocated for this command,
not a replacement log or a second call to the validator. -/
theorem serveLine_publication {old modern action memo replay installed state invocation line s}
    {live : World → Prop} {post : NU8Selection.Session → World → Prop}
    {after : NU8Selection.Session → World → Prop}
    (refs : NU8AttemptCapacity.References live) (initial : live s)
    (publication : ∀ attempts t, AttemptSpoolOpened attempts s t → live t →
      At (servedPublication ⟨old,modern,action,attempts,memo⟩ replay installed state line invocation) t post)
    (dispose : ∀ attempts atWorld next t, AttemptSpoolOpened attempts s atWorld →
      servedPublication ⟨old,modern,action,attempts,memo⟩ replay installed state line invocation atWorld = .ok next t →
      post next t → At (discardSpool attempts) t (fun _ u => after next u)) :
    At (NU8Selection.serveLine replay installed state old modern action id
      (fun _ => none) memo invocation (line.utf8ByteSize + 1) line) s
      (fun _ u => ∃ next, after next u) := by
  unfold NU8Selection.serveLine Report.withAttempts
  obtain ⟨file,t,opened,ht⟩ := refs.alloc (none : Option (Except IO.Error (IO.FS.Handle × System.FilePath))) s initial
  refine At.bind (p := fun r w => r = file ∧ w = t) ⟨file,t,opened,rfl,rfl⟩ ?_
  rintro selectedFile selectedWorld ⟨sameFile,sameWorld⟩
  subst selectedFile selectedWorld
  obtain ⟨stats,u,allocated,hu⟩ := refs.alloc ({} : Report.AttemptStats) t ht
  let attempts : Report.Attempts := ⟨file,stats,16 * 1024 * 1024⟩
  have spool : AttemptSpoolOpened attempts s u := ⟨file,stats,t,opened,allocated,rfl⟩
  obtain ⟨next,v,ran,completed⟩ := publication attempts u spool hu
  obtain ⟨_,z,clean,done⟩ := dispose attempts u next v spool ran completed
  unfold servedPublication at ran
  obtain ⟨pair,w,checked,returned⟩ := BranchProbe.returned_bind ran
  obtain ⟨rfl,rfl⟩ := EST.Out.ok.inj returned
  refine ⟨(),z,?_,pair.1,done⟩
  change EST.bind (instMonadFinallyEIO._aux_1 _ (fun _ => discardSpool attempts)) _ t = _
  have finishCore : (do
      let fresh ← (IO.mkRef ({} : Report.AttemptStats) : IO _)
      discard <| Report.publishThenReport (do
        let result ← NU8Selection.operate replay state line old modern
          ⟨file,fresh,16 * 1024 * 1024⟩ id (fun _ => none) memo action
        installed.set result.1
        return result) fun (next,response) =>
          NU8Selection.report replay next response invocation (line.utf8ByteSize + 1)
            (some ⟨file,fresh,16 * 1024 * 1024⟩) : IO Unit) t = .ok () w := by
    refine bind_run allocated ?_
    change EST.bind _ (fun _ => EST.pure ()) u = _
    have observed : Report.publishThenReport (do
        let result ← NU8Selection.operate replay state line old modern
          ⟨file,stats,16 * 1024 * 1024⟩ id (fun _ => none) memo action
        installed.set result.1
        return result) (fun (next,response) =>
          NU8Selection.report replay next response invocation (line.utf8ByteSize + 1)
            (some ⟨file,stats,16 * 1024 * 1024⟩)) u = .ok pair w := checked
    simp only [EST.bind, observed, EST.pure]
  simp only [instMonadFinallyEIO._aux_1, EST.bind, finishCore, clean]
  rfl

/-- Provisioned key material, profile, genesis and local allocations. No
initialized state, prefix success, or validation result is an input. -/
structure WorkerOpening (options : NU8Acceptance.WorkerOptions) (startup : ExecutionConfig.Startup)
    (profileBytes raw : ByteArray) (cut : Option Nat) (live : World → Prop) where
  keys : SaplingGroth16.Keys
  sprout : JoinSplitPlan.Groth16Route
  phgr : JoinSplitPlan.PhgrRoute
  admission : Admission
  selected : options.startup = some startup
  grothKeys : Service live (JoinSplitProofs.initializeRoute options.authorization.sproutGroth16) sprout
  saplingKeys : Service live options.authorization.saplingKeys (some keys)
  phgrKeys : Service live (JoinSplitProofs.initializePhgrRoute startup.config.authorization.sproutPhgr) phgr
  profile : Service live (IO.FS.readBinFile startup.profile) profileBytes
  admitted : admitReplay profileBytes options.legacyH600 cut = .ok admission
  supported : ∃ checked, checkLocalReplay startup.config admission = .ok checked
  genesis : LocalHeader.GenesisInput admission.deployment raw
  rawFile : Service live (IO.FS.withFile startup.raw .read fun file =>
    file.read (USize.ofNat (Zcash.Types.maxBlockBytes + 1))) raw
  allocate : ∀ monitor t, live t → At
    (allocateLocalReplayProviders monitor keys sprout phgr startup.config) t (fun _ u => live u)

def WorkerOpening.Established {options startup profileBytes raw cut live}
    (input : WorkerOpening options startup profileBytes raw cut live) (setup : ReplaySetup) : Prop :=
  setup.providers.execution = some startup.config ∧ setup.providers.localSapling = some input.keys ∧
    RawGenesisSetup profileBytes raw options.legacyH600 cut setup ∧
    ∃ paths monitor t u, live t ∧
      NU8Acceptance.prepareWorkerReplay options paths cut monitor t = .ok setup u

theorem WorkerOpening.prepare {options startup profileBytes raw cut live paths monitor s}
    (input : WorkerOpening options startup profileBytes raw cut live) (initial : live s) :
    At (NU8Acceptance.prepareWorkerReplay options paths cut monitor) s
      (fun setup t => live t ∧ input.Established setup) := by
  suffices run : At (NU8Acceptance.prepareWorkerReplay options paths cut monitor) s
      (fun setup t => live t ∧ setup.providers.execution = some startup.config ∧
        setup.providers.localSapling = some input.keys ∧
        RawGenesisSetup profileBytes raw options.legacyH600 cut setup) by
    obtain ⟨setup,u,ran,hu,config,keys,genesis⟩ := run
    exact ⟨setup,u,ran,hu,config,keys,genesis,paths,monitor,s,u,initial,ran⟩
  unfold NU8Acceptance.prepareWorkerReplay
  rw [input.selected]
  refine (openLocalReplay_complete (input.profile s initial) input.admitted input.supported
    input.genesis input.rawFile).bind ?_
  rintro opening t ⟨ht,admitted,initialized,genesis⟩
  apply (input.grothKeys t ht).bind
  rintro _ u ⟨rfl,hu⟩
  apply (input.saplingKeys u hu).bind
  rintro _ v ⟨rfl,hv⟩
  apply (input.phgrKeys v hv).bind
  rintro _ w ⟨rfl,hw⟩
  exact prepareLocalReplay_complete hw admitted initialized genesis (input.allocate monitor)

/-- The selected startup portion of the actual acceptance and selection
workers. The file wrapper cannot choose any other historical exchange or
Action policy after raw-genesis initialization. -/
theorem replayPrepared_raw_complete {m options paths setup lines s profileBytes raw overlay cut}
    {live : IO.FS.Handle → Nat → World → Prop}
    (selection : options.startup.isSome = true)
    (genesis : RawGenesisSetup profileBytes raw overlay cut setup)
    (openFile : At (IO.FS.Handle.mk paths.historical.advance .read) s (fun file t => live file 0 t))
    (files : ∀ file t, live file 0 t →
      HistoricalPrefixFile setup file id (options.authorization.action.map NU8Acceptance.historicalAction)
        lines (live file) (HistoricalAttemptPrefixSupply m (live file)) t) :
    At (NU8Acceptance.replayPrepared options paths setup) s (fun replay u =>
      (∃ file, live file setup.last u) ∧
      HistoricalReplay m (historicalReceiptMode setup.providers
        (options.authorization.action.map NU8Acceptance.historicalAction)) setup lines replay ∧
      Zcash.Validation.Historical.LocalHeader.GenesisSource setup.deployment raw replay.initial ∧
      SelectedPrefixParent replay.controller.active) := by
  unfold NU8Acceptance.replayPrepared
  apply openFile.bind
  intro file t ht
  simp only [selection, ↓reduceIte]
  refine At.bind (p := fun (use : HistoricalUse) w => use = id ∧ live file 0 w) (At.pure ⟨rfl,ht⟩) ?_
  rintro use u ⟨same,hu⟩
  subst use
  exact (replayFile_raw_complete genesis (files file u hu) hu).weaken
    (fun _ _ result => ⟨⟨file,result.1⟩,result.2⟩)

def WorkerOpening.Replayed {options startup profileBytes raw cut live}
    (input : WorkerOpening options startup profileBytes raw cut live) (m : Zcash.Experimental.NU8.Acceptance.Meaning)
    (lines : Nat → String) (setup : ReplaySetup) (replay : Replay) : Prop :=
  input.Established setup ∧
  HistoricalReplay m (historicalReceiptMode setup.providers
    (options.authorization.action.map NU8Acceptance.historicalAction)) setup lines replay ∧
  LocalHeader.GenesisSource setup.deployment raw replay.initial ∧ SelectedPrefixParent replay.controller.active

/-- File effects and source inputs for the exact reached parents. Completion
of the replay, including the final cut and EOF checks, is derived below. -/
structure WorkerOpening.Prefix {options startup profileBytes raw cut live}
    (input : WorkerOpening options startup profileBytes raw cut live) (m : Zcash.Experimental.NU8.Acceptance.Meaning)
    (lines : Nat → String) (paths : NU8Acceptance.WorkerPaths) where
  positioned : IO.FS.Handle → Nat → World → Prop
  openFile : ∀ t, live t → At (IO.FS.Handle.mk paths.historical.advance .read) t
    (fun file u => positioned file 0 u)
  files : ∀ setup, input.Established setup → ∀ file t, positioned file 0 t →
    HistoricalPrefixFile setup file id (options.authorization.action.map NU8Acceptance.historicalAction)
      lines (positioned file) (HistoricalAttemptPrefixSupply m (positioned file)) t
  finished : ∀ setup, input.Established setup → ∀ file u, positioned file setup.last u → live u

theorem WorkerOpening.Prefix.replay {options startup profileBytes raw cut live paths m lines setup s}
    {input : WorkerOpening options startup profileBytes raw cut live}
    (data : input.Prefix m lines paths) (established : input.Established setup) (initial : live s) :
    At (NU8Acceptance.replayPrepared options paths setup) s
      (fun replay t => live t ∧ input.Replayed m lines setup replay) := by
  refine (replayPrepared_raw_complete (options := options) (paths := paths) (live := data.positioned)
    (by simp [input.selected]) established.2.2.1 (data.openFile s initial) (data.files setup established)).weaken ?_
  rintro r u ⟨⟨file,hu⟩,source⟩
  exact ⟨data.finished setup established file u hu,established,source⟩

/-- The measured reader, installed cell and reached command are sequenced
    by one invocation of the selected worker. -/
theorem serveIteration_line {replay state old modern action exchange tree memo invocation
    body width s t u} {installed : IO.Ref NU8Selection.Session} {reader : Frames.Reader}
    {post : World → Prop}
    (readState : (installed.get : IO _) s = .ok state t)
    (readLine : reader.readMeasured t = .ok (.line body width) u)
    (command : At (NU8Selection.serveLine replay installed state old modern action exchange tree memo
      invocation width body) u (fun _ z => post z)) :
    At (NU8Selection.serveIteration replay installed old modern action exchange tree memo reader invocation) s
      (fun result z => result = some (invocation + 1) ∧ post z) := by
  unfold NU8Selection.serveIteration
  obtain ⟨_,z,ran,done⟩ := command
  exact ⟨_,z,bind_run readState (bind_run readLine (bind_run ran rfl)),rfl,done⟩

/-- An EOF is a real reader observation. The final state is the value of the
    installed cell after that observation, not a reconstruction from output. -/
theorem serveIteration_eof {replay state old modern action exchange tree memo invocation s t u}
    {installed : IO.Ref NU8Selection.Session} {reader : Frames.Reader}
    (readState : (installed.get : IO _) s = .ok state t)
    (eof : reader.readMeasured t = .ok .eof u) :
    NU8Selection.serveIteration replay installed old modern action exchange tree memo reader invocation s = .ok none u := by
  unfold NU8Selection.serveIteration
  exact bind_run readState (bind_run eof rfl)

/-- A finite reached trace of the real worker. Every successor uses the
    unique world returned by the prior command, including stopped and stale
    operations. Only the EOF constructor can return an installed session. -/
inductive SelectorFrames (turn : Nat → IO (Option Nat)) (installed : IO.Ref NU8Selection.Session)
    (post : NU8Selection.Session → World → Prop) : Nat → World → Prop where
  | eof (ran : turn next s = .ok none t) (readState : At installed.get t post) :
      SelectorFrames turn installed post next s
  | next (ran : turn next s = .ok (some (next + 1)) t)
      (tail : SelectorFrames turn installed post (next + 1) t) : SelectorFrames turn installed post next s

/-- Earlier actual turns can reach a publication command without assuming
anything about what the loop will return. -/
inductive SelectorLead (turn : Nat → IO (Option Nat)) : Nat → World → Nat → World → Prop where
  | here : SelectorLead turn next s next s
  | next (ran : turn next s = .ok (some (next + 1)) t)
      (tail : SelectorLead turn (next + 1) t finishAt u) : SelectorLead turn next s finishAt u

theorem SelectorLead.finish {turn installed post i s j t}
    (lead : SelectorLead turn i s j t) (last : SelectorFrames turn installed post j t) :
    SelectorFrames turn installed post i s := by
  induction lead with
  | here => exact last
  | next ran _ ih => exact .next ran (ih last)

/-- At the final command the reader returns EOF and both reads of the
installed cell see the exact delivered value. No consensus fact or
property of the final book is part of this operational obligation. -/
def ReadThroughEOF (installed : IO.Ref NU8Selection.Session) (reader : Frames.Reader)
    (next : NU8Selection.Session) (s : World) : Prop :=
  ∃ t u v, (installed.get : IO _) s = .ok next t ∧ reader.readMeasured t = .ok .eof u ∧
    (installed.get : IO _) u = .ok next v

theorem SelectorFrames.lastPublication {old modern action memo replay state invocation line s t u}
    {installed : IO.Ref NU8Selection.Session} {reader : Frames.Reader}
    {live : World → Prop} {good : NU8Selection.Session → Prop}
    (readState : (installed.get : IO _) s = .ok state t)
    (readLine : reader.readMeasured t = .ok (.line line (line.utf8ByteSize + 1)) u)
    (refs : NU8AttemptCapacity.References live) (initial : live u)
    (publication : ∀ attempts w, AttemptSpoolOpened attempts u w → live w →
      At (servedPublication ⟨old,modern,action,attempts,memo⟩ replay installed state line invocation) w
        (fun next _ => good next))
    (dispose : ∀ attempts w next z, AttemptSpoolOpened attempts u w →
      servedPublication ⟨old,modern,action,attempts,memo⟩ replay installed state line invocation w = .ok next z →
      At (discardSpool attempts) z (fun _ => ReadThroughEOF installed reader next)) :
    SelectorFrames (NU8Selection.serveIteration replay installed old modern action id
      (fun _ => none) memo reader) installed (fun next _ => good next) invocation s := by
  have lineRun := serveLine_publication (replay := replay) (installed := installed)
    (state := state) (invocation := invocation) (line := line)
    (after := fun next v => good next ∧ ReadThroughEOF installed reader next v)
    refs initial publication (fun attempts w next z opened ran valid =>
      (dispose attempts w next z opened ran).weaken fun _ _ eof => ⟨valid,eof⟩)
  obtain ⟨_,v,ran,rfl,next,valid,t',u',v',readNext,eof,finalRead⟩ :=
    serveIteration_line readState readLine lineRun
  exact .next ran (.eof (serveIteration_eof readNext eof) ⟨next,v',finalRead,valid⟩)

private theorem loop_bind_assoc (x : IO α) (next : α → IO β) (last : β → IO γ) :
    ((x >>= next) >>= last) = (x >>= fun a => next a >>= last) := by
  funext s
  change EST.bind (EST.bind x next) last s = EST.bind x (fun a => EST.bind (next a) last) s
  cases h : x s <;> simp only [EST.bind,h]

private theorem loop_pure_bind (x : α) (next : α → IO β) :
    (pure x >>= next : IO β) = next x := rfl

private theorem SelectorFrames.run {turn installed post next s}
    (frames : SelectorFrames turn installed post next s) :
    At ((Lean.Loop.forIn ({} : Lean.Loop) next (fun _ i => do
      let some next ← turn i | return .done i
      return .yield next)) >>= fun _ => installed.get) s post := by
  induction frames with
  | eof ran readState =>
    rw [Lean.Loop.forIn, repeatM.Internal.eq_of_monadTail, repeatM.body]
    obtain ⟨r,z,read,done⟩ := readState
    refine ⟨r,z,?_,done⟩
    simp only [loop_bind_assoc]
    exact bind_run ran read
  | next ran _ ih =>
    unfold Lean.Loop.forIn at ih
    rw [Lean.Loop.forIn, repeatM.Internal.eq_of_monadTail, repeatM.body]
    obtain ⟨r,z,read,done⟩ := ih
    refine ⟨r,z,?_,done⟩
    simp only [loop_bind_assoc]
    apply bind_run ran
    simpa only [loop_bind_assoc, loop_pure_bind] using read

/-- The selected startup report has the same immutable route marker as the
    first command, before any file iteration can install another state. -/
def selectorStartupReport (replay : NU8Prefix.Replay) (initial : NU8Selection.Session)
    (old : BranchProbe.Providers) : IO Unit :=
  NU8Selection.report replay initial {status := .checked, rank := some 0, full := true}
    0 0 (execution := old.execution)

/-- Consume the selected worker's actual returned session. Startup report,
    allocation, measured reads and the endpoint-specific command effects
    are distinct obligations. No equality to a separately replayed book is
    an input to the loop proof. -/
theorem selector_serve_complete {replay initial old modern action exchange tree memo reader s}
    {post : NU8Selection.Session → World → Prop}
    {live : World → Prop}
    (opening : At (selectorStartupReport replay initial old) s (fun _ t => live t))
    (allocate : ∀ t, live t → At (IO.mkRef initial) t fun installed u =>
      SelectorFrames (NU8Selection.serveIteration replay installed old modern action exchange tree memo reader)
        installed post 1 u) :
    At (NU8Selection.serve replay initial old modern action exchange tree memo reader) s post := by
  unfold NU8Selection.serve
  apply opening.bind
  intro _ t ht
  apply (allocate t ht).bind
  intro installed u frames
  exact frames.run

private theorem preserveFinally {act : IO α} {cleanup : IO Unit} {s : World}
    {p q : α → World → Prop}
    (ran : At act s p) (dispose : ∀ a t, p a t → At cleanup t (fun _ z => q a z)) :
    At (tryFinally act cleanup) s q := by
  obtain ⟨a,t,ran,valid⟩ := ran
  obtain ⟨_,u,removed,kept⟩ := dispose a t valid
  refine ⟨a,u,?_,kept⟩
  change EST.bind (instMonadFinallyEIO._aux_1 act (fun _ => cleanup)) _ s = _
  simp only [EST.bind,instMonadFinallyEIO._aux_1,ran,removed]
  rfl

def closeSelectorProviders (modern : NU8Acceptance.Providers) : IO Unit := NU8Acceptance.close modern

def selectorInitial (replay : Replay) (session : Nat) (batch : Option NU8BatchOwner.Handle) :
    NU8Selection.Session :=
  {book := start replay.controller session ⟨.missing,0,none⟩, batch}

/-- Host obligations for the selected worker. Both retirement callbacks
refer to the allocated monitor and to the world returned by the real
operation; modern teardown precedes the final historical teardown. -/
structure SelectorWorkerServices {options startup profileBytes raw height live}
    (input : WorkerOpening options startup profileBytes raw (some height) live)
    (paths : NU8Acceptance.WorkerPaths) (s : World) where
  ownerAt : Nat → Option NU8BatchOwner.Handle → World → Prop
  ready : Nat → Option NU8BatchOwner.Handle → NU8Acceptance.Providers → World → Prop
  opened : Nat → Option NU8BatchOwner.Handle → NU8Acceptance.Providers → Frames.Reader → World → Prop
  monitorRef : At (IO.mkRef false) s (fun _ t => live t)
  retireReplay : ∀ broken t setup u replay v,
    (IO.mkRef false : IO _) s = .ok broken t →
    NU8Acceptance.prepareWorkerReplay options paths (some height) (some {broken}) t = .ok setup u →
    NU8Acceptance.replayPrepared options paths setup u = .ok replay v → live v →
    At (NU8Prefix.stopReplay setup.providers (some {broken})) v (fun _ w => live w)
  random : ∀ t, live t → At (IO.getRandomBytes 8) t (fun _ u => live u)
  owner : ∀ session t, live t →
    At (options.spendBatch.mapM (NU8BatchOwner.create session)) t (ownerAt session)
  setupModern : ∀ setup, input.Established setup → ∀ session monitor batch t, ownerAt session batch t →
    At (NU8Acceptance.setupProviders options paths setup.providers.localSapling (some monitor) batch
      #["python3","-I","-S","-B","tools/nu8_header_provider.py"] 60000
      NU8MixedShieldedWire.productionLimits NU8OldScript.maxTranscriptBytes) t (ready session batch)
  reader : ∀ session batch modern t, ready session batch modern t →
    At (do Frames.Reader.ofStream (← IO.getStdin) (options.frameBytes - 1)) t
      (opened session batch modern)
  close : ∀ broken t setup u,
    (IO.mkRef false : IO _) s = .ok broken t →
    NU8Acceptance.prepareWorkerReplay options paths (some height) (some {broken}) t = .ok setup u →
    ∀ replay v, NU8Acceptance.replayPrepared options paths setup u = .ok replay v →
    ∀ session batch modern stream r, opened session batch modern stream r →
    ∀ next v, NU8Selection.serve replay (selectorInitial replay session batch) setup.providers modern
      options.authorization.action id (fun _ => none) none stream r = .ok next v →
    At (closeSelectorProviders modern) v fun _ w =>
      At (NU8Prefix.stopReplay setup.providers (some {broken})) w (fun _ _ => True)

/-- The selected `runWorker` route keeps exactly the historical provider used
during startup. No native replacement lifetime or memo can be inserted before
the actual returned session; only real operational effects surround the loop. -/
theorem selector_worker_local_complete
    {options : NU8Acceptance.WorkerOptions} {paths : NU8Acceptance.WorkerPaths}
    {height s m lines startup profileBytes raw} {live : World → Prop}
    {good : NU8Selection.Session → Prop}
    (input : WorkerOpening options startup profileBytes raw (some height) live)
    (data : input.Prefix m lines paths)
    (services : SelectorWorkerServices input paths s)
    (reports : ∀ setup replay, input.Replayed m lines setup replay →
      ∀ session batch modern stream t, services.opened session batch modern stream t →
      let initial := selectorInitial replay session batch
      At (selectorStartupReport replay initial setup.providers) t (fun _ => services.opened session batch modern stream) ∧
        ∀ u, services.opened session batch modern stream u → At (IO.mkRef initial) u (fun installed z =>
          SelectorFrames (NU8Selection.serveIteration replay installed setup.providers modern
            options.authorization.action id (fun _ => none) none stream) installed (fun next _ => good next) 1 z)) :
    At (NU8Selection.runWorker options paths height id (fun _ => none)) s (fun returned _ => good returned) := by
  unfold NU8Selection.runWorker
  obtain ⟨broken,t,allocated,ht⟩ := services.monitorRef
  refine At.bind (p := fun b v => b = broken ∧ v = t) ⟨broken,t,allocated,rfl,rfl⟩ ?_
  rintro b v ⟨sameRef,sameWorld⟩
  subst b v
  let monitor : NoteTree.Supervision := {broken}
  obtain ⟨setup,u,prepared,hu,established⟩ := input.prepare (paths := paths) (monitor := some monitor) ht
  refine At.bind (p := fun a v => a = setup ∧ v = u) ⟨setup,u,prepared,rfl,rfl⟩ ?_
  rintro a v ⟨sameSetup,sameWorld⟩
  subst a v
  obtain ⟨replay,replayedAt,replayed,hw,source⟩ := data.replay established hu
  have replayDone : At (tryFinally (NU8Acceptance.replayPrepared options paths setup)
      (NU8Prefix.stopReplay setup.providers (some monitor))) u (fun r v => r = replay ∧ live v) := by
    refine preserveFinally (p := fun r v => r = replay ∧ v = replayedAt) ⟨replay,replayedAt,replayed,rfl,rfl⟩ ?_
    rintro r v ⟨sameReplay,sameWorld⟩
    subst r v
    exact (services.retireReplay broken t setup u replay replayedAt allocated prepared replayed hw).weaken
      fun _ _ alive => ⟨rfl,alive⟩
  apply replayDone.bind
  rintro r v ⟨sameReplay,hv⟩
  subst r
  have localStartup : options.startup.isSome = true := by simp [input.selected]
  have absent : options.startup.isNone = false := by simp [input.selected]
  simp only [localStartup, absent, Bool.false_and, ↓reduceIte, loop_pure_bind]
  apply preserveFinally (p := fun next w => good next ∧
    At (NU8Prefix.stopReplay setup.providers (some monitor)) w (fun _ _ => True)) _
    (fun _ _ ⟨kept,close⟩ => close.weaken fun _ _ _ => kept)
  apply (services.random v hv).bind
  intro bytes w hw
  let session := bytes.toUInt64LE!.toNat
  apply (services.owner session w hw).bind
  intro batch z hz
  apply (services.setupModern setup established session monitor batch z hz).bind
  intro modern q hq
  apply preserveFinally (p := fun next w => ∃ stream r, services.opened session batch modern stream r ∧
    NU8Selection.serve replay (selectorInitial replay session batch) setup.providers modern
      options.authorization.action id (fun _ => none) none stream r = .ok next w ∧ good next) _
    (fun next v ⟨stream,r,opened,ran,kept⟩ =>
      (services.close broken t setup u allocated prepared replay replayedAt replayed
        session batch modern stream r opened next v ran).weaken
        fun _ _ close => ⟨kept,close⟩)
  apply (services.reader session batch modern q hq).bind
  intro stream r hr
  obtain ⟨printed,frames⟩ := reports setup replay source session batch modern stream r hr
  obtain ⟨next,w,ran,kept⟩ := selector_serve_complete printed frames
  exact ⟨next,w,ran,stream,r,hr,ran,kept⟩

end Zcash.Runtime.NU8Capacity.Selection
