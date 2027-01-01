module

public import Zcash.Runtime.NU8ServeProof
import all Zcash.Runtime.NU8ServeProof
import all Zcash.Runtime.NU8Acceptance
import all Zcash.Runtime.NU8AttemptCapacity
import all Zcash.Runtime.NU8Prefix
import all Zcash.Runtime.Report
import all Zcash.Experimental.NU8.Acceptance.SourceHistory
import all Zcash.Experimental.NU8.Acceptance.State
import all Init.System.IO
import all Init.System.ST

@[expose] public section

namespace Zcash.Runtime.NU8Capacity.AcceptanceWorker

open Lean Zcash.Experimental.NU8 Acceptance NU8Acceptance NU8AttemptCapacity
open Zcash.Chain.Historical Zcash.Runtime.Historical NU8Prefix
open Zcash.Runtime.NU8Capacity.Selection (WorkerOpening AttemptSpoolOpened discardSpool)

/-- The measured command is the original one-block switch, with no detach and
no separately supplied prepared block. This is only a parser judgment. -/
@[no_expose] def ActivationLine (line : String) (session : Nat) (source : Retained.Input) : Prop :=
  NU8Acceptance.decode line = .ok ⟨session, 0, .change [] [source]⟩

/-- Public syntax witness for a single original block. It requires the
canonical JSON and wire fields only, not a decoded internal command type. -/
theorem ActivationLine.ofWire {line session source value block}
    (parsed : Json.parse line = .ok value) (canonical : value.compress = line)
    (shape : ∃ fields, value.getObj? = .ok fields ∧ fields.size = 5 ∧
      ["op","session","generation","detach","blocks"].all (fields.contains ·) = true)
    (owner : value.getObjValAs? Nat "session" = .ok session)
    (generation : value.getObjValAs? Nat "generation" = .ok 0)
    (operation : value.getObjValAs? String "op" = .ok "switch")
    (detach : value.getObjValAs? (List Nat) "detach" = .ok [])
    (blocks : value.getObjValAs? (List Json) "blocks" = .ok [block])
    (inputShape : ∃ fields, block.getObj? = .ok fields ∧ fields.size = 2 ∧
      ["sourceHex","receivedAt"].all (fields.contains ·) = true)
    (received : block.getObjValAs? Nat "receivedAt" = .ok source.receivedAt)
    (receivedABI : source.receivedAt < 2 ^ 64)
    (raw : (block.getObjVal? "sourceHex" >>= Zcash.Runtime.WireV7.Transport.decodeHex) = .ok source.raw) :
    ActivationLine line session source := by
  obtain ⟨obj,atObj,count,fields⟩ := shape
  obtain ⟨inputObj,atInput,inputCount,inputFields⟩ := inputShape
  simp only [ActivationLine, NU8Acceptance.decode, parsed, bind, Except.bind, canonical, beq_self_eq_true,
    ↓reduceIte, owner, generation, operation, NU8Acceptance.exact,
    atObj, count, List.length_cons, List.length_nil, fields, Bool.and_true, pure, Except.pure,
    detach, blocks, List.mapM_cons, List.mapM_nil, NU8Acceptance.input, atInput, inputCount, inputFields,
    received, Nat.not_le_of_lt receivedABI]
  cases h : block.getObjVal? "sourceHex" <;> simp_all [bind, Except.bind]

/-- Concrete inputs for the selected individual checker, indexed by its own
recording allocation and by the authorization schedule derived from the source. -/
structure IndividualInputs (m : Meaning) (live : World → Prop) (p : Providers)
    (check : ActionCheck) (session : Nat) (parent : Zcash.Validation.Historical.State)
    (raw : Retained.Input) (i : SourceHistory.Input)
    (attempts : Report.Attempts) (execution : Option ExecutionConfig) (s : World) where
  domain : SupportedSource m (embed parent) 0 raw i
  allowed : SourceAllowed m (embed parent) 0 raw i p.scripts.pq.identity
  action : ActionMode p (some check)
  noConflict : (p.localRedJubjub && p.localSapling.isSome) = false
  profile : Profile p (scope (embed parent) 0 raw)
  refs : References live
  realization : ∀ trees mmr plan original,
    Admitted m (scope (embed parent) 0 raw) (i.fill trees mmr) plan p.scripts.pq.identity original →
      NU8SelectedEvidence.Realization m p.localSapling (some check) plan
  service : ∀ trees mmr plan original r,
    NU8SelectedEvidence.Selected m p.localSapling (some check) session (scope (embed parent) 0 raw)
      (i.fill trees mmr) plan p.scripts.pq.identity original r →
    ∀ record trace u, ObservedCells s record trace u → live u →
      ∃ job, Individual p live u ∧ Nonempty (WorkerRounds p live u job) ∧
        WorkerPrimitives live p (some check) m (scope (embed parent) 0 raw) (i.fill trees mmr) session job u ∧
        WorkerInputs m refs p (some check) (scope (embed parent) 0 raw) (i.fill trees mmr) session job plan r u
  spool : ∀ row t, ObservedAt p (some check) session (scope (embed parent) 0 raw) s row t execution →
    live t → At (attempts.record row) t (fun accepted u => accepted = true ∧ live u)

/-- This result identifies the new monetary balances with the independent
assessment of the source occurrences, including the reserve and both lockboxes. -/
def ActivationLedger (m : Meaning) (parent : Zcash.Validation.Historical.State)
    (raw : Retained.Input) (i : SourceHistory.Input) (state : State) : Prop :=
  Source m (scope (embed parent) 0 raw) state ∧
    state.balances = i.proposal.economics.after ∧
    state.nsmValueBalance = i.proposal.economics.change.child ∧
    Zcash.Experimental.NU8.Coins.AssessmentSource parent.profile (embed parent).parent.economics
      i.proposal.economics.funding i.proposal.rows i.proposal.economics

private theorem IndividualInputs.check {m live p check session parent raw i attempts execution s}
    (data : IndividualInputs m live p check session parent raw i attempts execution s)
    (width : session < 2 ^ 64) (ready : live s) :
    At (observedWorker p (some check) session attempts execution (scope (embed parent) 0 raw)) s
      (fun result t => live t ∧ ∃ out, result = .ok out ∧
        ActivationLedger m parent raw i out.after ∧ out.assurance.entries = []) := by
  obtain ⟨trees,mmr,plan,original,_,admitted⟩ := data.domain.admitted data.allowed
  obtain ⟨r,selected⟩ := (data.realization trees mmr plan original admitted).admitted session admitted
  have fresh := (selected.admitted.successor data.domain.faithful data.domain.initialS
    data.domain.initialM data.allowed.time).2
  have resolution := selected.admitted.toPreparedSource.resolution
  have ledger := resolution.ledger
  have assessed : Zcash.Experimental.NU8.Coins.AssessmentSource parent.profile (embed parent).parent.economics
      i.proposal.economics.funding i.proposal.rows i.proposal.economics := by
    have assessed := resolution.coins.assessment
    rw [resolution.profile] at assessed
    simpa only [Authorization.normalize, resolutionRequest, scope, embed, SourceHistory.Input.fill] using assessed
  apply observedCheck_records data.refs _ data.spool ready
  intro record trace u opened hu emit
  obtain ⟨job,individual,⟨rounds⟩,primitives,inputs⟩ :=
    data.service trees mmr plan original r selected record trace u opened hu
  have delivered := WorkerInputs.delivered selected width data.domain.generationABI inputs
  exact (individual_complete data.noConflict data.action data.profile ⟨data.refs⟩ individual rounds
    selected.admitted data.domain.faithful data.domain.initialS data.domain.initialM data.allowed.time primitives
    (fun entry mode a w reached obs t observed c hit v opened =>
      Classical.choice (delivered entry mode a w reached obs t observed c hit v opened)) emit hu).weaken (by
        rintro result t ⟨alive,out,rfl,after,deterministic⟩
        exact ⟨alive,out,rfl,⟨after.symm ▸ fresh,congrArg State.balances after |>.trans ledger.1,
          congrArg State.nsmValueBalance after |>.trans ledger.2,assessed⟩,deterministic⟩)

/-- All conclusions refer to the installed controller, not an outcome
rebuilt from the reporting JSON. There is exactly one new occurrence. -/
structure InstalledActivation (m : Meaning) (parent : Zcash.Validation.Historical.State)
    (raw : Retained.Input) (i : SourceHistory.Input) (returned : Retained.Controller) : Prop where
  cut : ActivationCut (embed parent)
  reached : ∃ edge : Retained.Edge,
    returned.active.records = [edge] ∧ edge.before = .historical parent ∧ edge.source = raw ∧
    edge.issued = 0 ∧ returned.generation = 1 ∧ returned.active.state = edge.after ∧
    ActivationLedger m parent raw i edge.checked.after ∧ edge.checked.assurance.entries = []

abbrev InstallCell := IO.Ref (Retained.Controller × Option Retained.Pending)

/-- The output sink sees the real worker's initialization report. -/
@[no_expose] def startupReport (p : Providers) (label : String) (replay : Replay) (past : Branch.Path)
    (initial : Retained.Controller) (execution : Option ExecutionConfig) : IO Unit :=
  NU8Acceptance.reply label replay past {outcome := ⟨initial,none,0⟩, pending := none, status := "initialized"}
    0 0 p.batch (execution := execution)

/-- The installation value used by a successful first one-block switch. -/
def activationInstall {parent : Zcash.Validation.Historical.State} {raw : Retained.Input} (session : Nat)
    (checked : Ready (scope (embed parent) 0 raw)) : Retained.Controller :=
  RetainedCore.install (c := Retained.Controller.start session parent) checked

private def commandResult (c : Retained.Controller) : NU8Acceptance.Result :=
  {outcome := ⟨c,none,1⟩, pending := none, committed := true}

private def switchReply (p : Providers) (label : String) (replay : Replay) (past : Branch.Path)
    (session : Nat) (raw : Retained.Input) (execution : Option ExecutionConfig)
    (result : NU8Acceptance.Result) (width : Nat) (attempts : Report.Attempts) : IO Unit :=
  let initial := Retained.Controller.start session past.state
  let plan := if execution.isSome && initial.generation != result.outcome.published.generation then
    NU8Acceptance.acceptancePlan initial (.ok (.change [] [raw])) result.outcome.progress else none
  NU8Acceptance.reply label replay past result 1 width p.batch (some attempts) (plan := plan)

/-- Output availability for the given installed result. In particular the
report includes `NU8MonetaryReadback.report` of this controller and prefix. -/
@[no_expose] def activationReport (p : Providers) (label : String) (replay : Replay) (past : Branch.Path)
    (session : Nat) (raw : Retained.Input) (execution : Option ExecutionConfig)
    (next : Retained.Controller) (width : Nat) (attempts : Report.Attempts) : IO Unit :=
  switchReply p label replay past session raw execution (commandResult next) width attempts

/-- Coherent readback after writing a specific value to the installation
cell: the next real command read returns EOF, without an intervening write. -/
def ReadThroughEOF (live : World → Prop) (cell : InstallCell) (reader : Frames.Reader)
    (value : Retained.Controller × Option Retained.Pending) (s : World) : Prop :=
  ∃ t u v, (cell.get : IO _) s = .ok value t ∧ reader.readMeasured t = .ok .eof u ∧
    (cell.get : IO _) u = .ok value v ∧ live v

/-- Services at one reached read. Output and cleanup are required only on
the actual allocated spool, checked occurrence, and cell written by this turn. -/
structure TurnServices (m : Meaning) (live : World → Prop) (p : Providers) (check : ActionCheck)
    (label : String) (replay : Replay) (past : Branch.Path) (reader : Frames.Reader)
    (execution : Option ExecutionConfig) (session : Nat) (raw : Retained.Input)
    (i : SourceHistory.Input) (cell : InstallCell) (width : Nat) (w : World) where
  inputs : ∀ attempts u, AttemptSpoolOpened attempts w u → live u →
    Nonempty (IndividualInputs m live p check session past.state raw i attempts execution u)
  report : ∀ attempts a, AttemptSpoolOpened attempts w a →
    ∀ out t, observedWorker p (some check) session attempts execution (scope (embed past.state) 0 raw) a =
        .ok (.ok out) t →
    let next := activationInstall session out
    ∀ u, (cell.set (next, none) : IO Unit) t = .ok () u → live u →
    At (activationReport p label replay past session raw execution next width attempts) u (fun _ v =>
      At (discardSpool attempts) v (fun _ z => ReadThroughEOF live cell reader (next, none) z))

/-- The measured source frame arrives after this worker's initialization
report and cell allocation, not after an arbitrary live world. -/
structure FrameServices (m : Meaning) (live : World → Prop) (p : Providers) (check : ActionCheck)
    (label : String) (replay : Replay) (past : Branch.Path) (reader : Frames.Reader)
    (execution : Option ExecutionConfig) (session : Nat) (raw : Retained.Input)
    (i : SourceHistory.Input) (s : World) where
  refs : References live
  startup : At (startupReport p label replay past (Retained.Controller.start session past.state) execution) s
    (fun _ t => live t)
  read : ∀ t, startupReport p label replay past (Retained.Controller.start session past.state) execution s =
      .ok () t →
    ∀ cell u, (IO.mkRef ((Retained.Controller.start session past.state, none) :
      Retained.Controller × Option Retained.Pending) : IO InstallCell) t = .ok cell u → live u →
    ∃ v w body width, (cell.get : IO _) u = .ok (Retained.Controller.start session past.state, none) v ∧
      reader.readMeasured v = .ok (.line body width) w ∧ ActivationLine body session raw ∧ live w ∧
      Nonempty (TurnServices m live p check label replay past reader execution session raw i cell width w)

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

private theorem loop_bind_assoc (x : IO α) (next : α → IO β) (last : β → IO γ) :
    ((x >>= next) >>= last) = (x >>= fun a => next a >>= last) := by
  funext s
  change EST.bind (EST.bind x next) last s = EST.bind x (fun a => EST.bind (next a) last) s
  cases h : x s <;> simp only [EST.bind,h]

private theorem loop_pure_bind (x : α) (next : α → IO β) :
    (pure x >>= next : IO β) = next x := rfl

private theorem operate_activation {check : Retained.Checker IO} {parent raw session h s t}
    {out : Ready (scope (embed parent) 0 raw)}
    (ran : check (scope (embed parent) 0 raw) s = .ok (.ok out) t) :
    NU8Acceptance.operate check (Retained.Controller.start session parent) none h (.ok (.change [] [raw])) s =
      .ok (commandResult (activationInstall session out)) t := by
  simp only [NU8Acceptance.operate,loop_pure_bind,Retained.selectHandles,Retained.selectHandles.go,
    Retained.switchM,RetainedCore.switchM,Zcash.Chain.Retained.switchM,RetainedCore.rewind,
    Zcash.Chain.Retained.rewind,RetainedCore.rebuildM,Zcash.Chain.Retained.rebuildM,
    RetainedCore.checkAt,loop_bind_assoc]
  exact bind_run ran rfl

private def activationPublication (p : Providers) (check : ActionCheck) (label : String) (replay : Replay)
    (past : Branch.Path) (cell : InstallCell) (session : Nat) (raw : Retained.Input)
    (width : Nat) (execution : Option ExecutionConfig) (attempts : Report.Attempts) : IO NU8Acceptance.Result :=
  Report.publishThenReport (do
    let result ← NU8Acceptance.operate
      (NU8Acceptance.observedCheck p (some check) session id attempts execution)
      (Retained.Controller.start session past.state) none p.batch (.ok (.change [] [raw]))
    cell.set (result.outcome.published,result.pending)
    return result) (fun result => switchReply p label replay past session raw execution result width attempts)

private def processActivation (p : Providers) (check : ActionCheck) (label : String) (replay : Replay)
    (past : Branch.Path) (cell : InstallCell) (session : Nat) (raw : Retained.Input)
    (width : Nat) (execution : Option ExecutionConfig) : IO Unit :=
  Report.withAttempts fun attempts =>
    discard <| activationPublication p check label replay past cell session raw width execution attempts

private theorem processActivation_run {p check label replay past cell session raw width execution w a b c t u z
    file stats next}
    (allocatedFile : (IO.mkRef none : IO _) w = .ok file a)
    (allocatedStats : (IO.mkRef ({} : Report.AttemptStats) : IO _) a = .ok stats b)
    (ran : NU8Acceptance.operate
      (NU8Acceptance.observedCheck p (some check) session id ⟨file,stats,16 * 1024 * 1024⟩ execution)
      (Retained.Controller.start session past.state) none p.batch (.ok (.change [] [raw])) b =
        .ok (commandResult next) c)
    (wrote : (cell.set (next, none) : IO Unit) c = .ok () t)
    (reported : activationReport p label replay past session raw execution next width
      ⟨file,stats,16 * 1024 * 1024⟩ t = .ok () u)
    (removed : discardSpool ⟨file,stats,16 * 1024 * 1024⟩ u = .ok () z) :
    processActivation p check label replay past cell session raw width execution w = .ok () z := by
  let attempts : Report.Attempts := ⟨file,stats,16 * 1024 * 1024⟩
  have observed : activationPublication p check label replay past cell session raw width execution attempts b =
      .ok (commandResult next) u := by
    unfold activationPublication Report.publishThenReport
    simp only [loop_bind_assoc]
    apply bind_run ran
    apply bind_run wrote
    simp only [loop_pure_bind]
    exact bind_run reported rfl
  unfold processActivation Report.withAttempts
  apply bind_run allocatedFile
  change EST.bind (instMonadFinallyEIO._aux_1 _ (fun _ => discardSpool attempts)) _ a = _
  have completed : (do
      let fresh ← (IO.mkRef ({} : Report.AttemptStats) : IO _)
      discard <| activationPublication p check label replay past cell session raw width execution
        ⟨file,fresh,16 * 1024 * 1024⟩ : IO Unit) a = .ok () u := by
    apply bind_run allocatedStats
    exact bind_run observed rfl
  change discardSpool attempts u = .ok () z at removed
  simp only [EST.bind, instMonadFinallyEIO._aux_1, completed, removed]
  rfl

private theorem processActivation_complete {m live p check label replay past reader execution session raw i cell width w}
    (service : TurnServices m live p check label replay past reader execution session raw i cell width w)
    (refs : References live) (owned : refs.owns cell)
    (width64 : session < 2 ^ 64) (cut : ActivationCut (embed past.state)) (ready : live w) :
    At (processActivation p check label replay past cell session raw width execution) w (fun _ u =>
      ∃ next, InstalledActivation m past.state raw i next ∧ ReadThroughEOF live cell reader (next, none) u) := by
  obtain ⟨file,a,allocFile,ha⟩ := refs.alloc (none : Option (Except IO.Error
    (IO.FS.Handle × System.FilePath))) w ready
  obtain ⟨stats,b,allocStats,hb⟩ := refs.alloc ({} : Report.AttemptStats) a ha
  let attempts : Report.Attempts := ⟨file,stats,16 * 1024 * 1024⟩
  have opened : AttemptSpoolOpened attempts w b := ⟨file,stats,a,allocFile,allocStats,rfl⟩
  obtain ⟨d⟩ := service.inputs attempts b opened hb
  obtain ⟨_,c,checked,hc,out,rfl,ledger,clean⟩ := d.check width64 hb
  let next := activationInstall session out
  have ran := operate_activation (check := observedWorker p (some check) session attempts execution)
    (session := session) (h := p.batch) checked
  obtain ⟨_,t,wrote,ht⟩ := refs.write cell (next, none) owned c hc
  obtain ⟨_,u,reported,disposed⟩ := service.report attempts b opened out c checked t wrote ht
  obtain ⟨_,z,removed,eof⟩ := disposed
  exact ⟨(),z,processActivation_run allocFile allocStats ran wrote reported removed,
    next,⟨cut,⟨_,rfl,rfl,rfl,rfl,rfl,rfl,ledger,clean⟩⟩,eof⟩

private theorem readCommand_activation {reader : Frames.Reader} {body width v w session raw}
    (read : reader.readMeasured v = .ok (.line body width) w)
    (parsed : ActivationLine body session raw) :
    NU8Acceptance.readCommand reader v =
      .ok (.ok (some ⟨session, 0, .change [] [raw]⟩),width) w := by
  unfold NU8Acceptance.readCommand
  unfold ActivationLine at parsed
  apply bind_run read
  simp only [parsed, Except.map]
  rfl

private theorem readCommand_eof {reader : Frames.Reader} {v w}
    (read : reader.readMeasured v = .ok .eof w) :
    NU8Acceptance.readCommand reader v = .ok (.ok none,0) w := by
  unfold NU8Acceptance.readCommand
  exact bind_run read rfl

/-- Consume the actual acceptance loop's publication and EOF. This unfolds the
production loop, rather than wrapping it in a second executable loop. -/
theorem serve_activation {m live p check label replay past reader execution session raw i s}
    (service : FrameServices m live p check label replay past reader execution session raw i s)
    (width64 : session < 2 ^ 64) (cut : ActivationCut (embed past.state)) :
    At (NU8Acceptance.serve p (some check) id label replay past
      (Retained.Controller.start session past.state) reader execution) s
      (fun returned t => live t ∧ InstalledActivation m past.state raw i returned) := by
  unfold NU8Acceptance.serve
  obtain ⟨_,t,printed,ht⟩ := service.startup
  obtain ⟨cell,u,alloc,owned,hu⟩ := service.refs.allocOwned
    ((Retained.Controller.start session past.state, none) : Retained.Controller × Option Retained.Pending) t ht
  obtain ⟨v,w,body,width,first,got,parsed,hw,⟨services⟩⟩ := service.read t printed cell u alloc hu
  obtain ⟨_,z,turn,next,sound,v',w',z',installed,eof,finalRead,hz⟩ :=
    processActivation_complete services service.refs owned width64 cut hw
  refine ⟨next,z',bind_run printed (bind_run alloc ?_),hz,sound⟩
  simp only [ForIn.forIn]
  rw [Lean.Loop.forIn, repeatM.Internal.eq_of_monadTail, repeatM.body]
  simp only [loop_bind_assoc, loop_pure_bind]
  apply bind_run first
  apply bind_run (readCommand_activation got parsed)
  simp only [NU8Acceptance.Command.matches, Retained.Controller.start, beq_self_eq_true, Bool.and_self,
    ↓reduceIte, loop_bind_assoc, loop_pure_bind]
  apply bind_run turn
  rw [repeatM.Internal.eq_of_monadTail, repeatM.body]
  simp only [loop_bind_assoc]
  apply bind_run installed
  apply bind_run (readCommand_eof eof)
  simp only [loop_pure_bind]
  exact bind_run finalRead rfl

/-- The exact startup-to-serving effect trace; no controller or validation
result occurs here. The stream and providers may not be chosen independently
of these returns. -/
structure RuntimeOpened (options : WorkerOptions) (paths : WorkerPaths) (setup : ReplaySetup)
    (headerCommand : Array String) (deadline : Nat) (limits : NU8MixedShieldedWire.Limits)
    (oldLimit : Nat) (p : Providers) (reader : Frames.Reader) (session : Nat) (z : World) : Prop where
  reached : ∃ (start t u v : World) (bytes : ByteArray) (batch : Option NU8BatchOwner.Handle),
    session = bytes.toUInt64LE!.toNat ∧
    IO.getRandomBytes 8 start = .ok bytes t ∧
    options.spendBatch.mapM (NU8BatchOwner.create session) t = .ok batch u ∧
    setupProviders options paths setup.providers.localSapling none batch headerCommand deadline limits oldLimit u =
      .ok p v ∧
    (do Frames.Reader.ofStream (← IO.getStdin) (options.frameBytes - 1) : IO _) v = .ok reader z

/-- Operational effects of the actual acceptance-worker entry point.
The command services receive the raw replay and runtime that the worker reached. -/
structure WorkerServices {options startup profileBytes genesis live}
    (opening : WorkerOpening options startup profileBytes genesis none live)
    (paths : WorkerPaths) (check : ActionCheck) (m : Meaning) (lines : Nat → String)
    (headerCommand : Array String) (deadline : Nat) (limits : NU8MixedShieldedWire.Limits)
    (oldLimit : Nat) (source : Retained.Input) (i : SourceHistory.Input) where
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
  frames : ∀ setup replay, opening.Replayed m lines setup replay →
    ∀ p reader session t, RuntimeOpened options paths setup headerCommand deadline limits oldLimit p reader session t →
    live t →
    let past := replay.controller.active
    let co := past.state.profile.consensus
    let label := if co.subsidy.fundingStreams.any (Economics.redirected co (past.state.height + 1))
      then "funded-history" else "historical"
    FrameServices m live p check label replay past reader setup.providers.execution session source i t
  close : ∀ setup p reader session t,
    RuntimeOpened options paths setup headerCommand deadline limits oldLimit p reader session t →
    ∀ u, live u → At (closeRefused p) u (fun _ _ => True)

private theorem suffix_empty {base path : Branch.Path} {edges}
    (walk : Branch.Suffix base edges path) (empty : path.records = []) : path = base := by
  cases walk with
  | here => rfl
  | next _ => cases empty

/-- The production acceptance worker starts at raw genesis, consumes a
nonempty selected historical prefix, publishes the first modern occurrence,
and returns precisely the controller read from its installed cell at EOF.
The cut conditions concern the admitted deployment's schedule alone. -/
theorem runWorker_activation {options startup profileBytes genesis live paths check m lines
    headerCommand deadline limits oldLimit source i s}
    (opening : WorkerOpening options startup profileBytes genesis none live)
    (data : opening.Prefix m lines paths)
    (action : options.authorization.action = some check)
    (positive : 0 < opening.admission.last)
    (scheduled : opening.admission.deployment.consensus.activations.nu8 = some (opening.admission.last + 1))
    (service : WorkerServices opening paths check m lines headerCommand deadline limits oldLimit source i)
    (initial : live s) :
    At (NU8Acceptance.runWorker options paths id .historical headerCommand deadline limits oldLimit) s
      (fun returned _ => ∃ setup replay,
        opening.Replayed m lines setup replay ∧
        HistoricalReplay m (.actionFull true) setup lines replay ∧
        replay.controller.active.records ≠ [] ∧ InstalledActivation m replay.controller.active.state source i returned) := by
  unfold NU8Acceptance.runWorker
  simp only [opening.selected, Option.isSome_some, ↓reduceIte]
  apply (opening.prepare (paths := paths) (monitor := none) initial).bind
  rintro setup t ⟨ht,established⟩
  apply (preserveFinally (q := fun replay u => live u ∧ opening.Replayed m lines setup replay)
    (data.replay established ht) (fun _ w h =>
      (service.stop setup established w h.1).weaken fun _ _ alive => ⟨alive,h.2⟩)).bind
  rintro replay u ⟨hu,replayed⟩
  obtain ⟨admission, admitted, deployment, _, cut⟩ := established.2.2.1.admission
  have same := Except.ok.inj (admitted.symm.trans opening.admitted)
  subst admission
  have mode : historicalReceiptMode setup.providers (options.authorization.action.map historicalAction) =
      .actionFull true := by
    simp only [action, Option.map_some, historicalReceiptMode, historicalAction,
      established.2.1, Option.isSome_some]
    rfl
  have history : HistoricalReplay m (.actionFull true) setup lines replay := mode ▸ replayed.2.1
  have height : replay.controller.active.state.height = opening.admission.last :=
    history.spine.height.trans (history.cut.trans cut)
  have nonempty : replay.controller.active.records ≠ [] := by
    intro empty
    have genesisHeight := established.2.2.1.coordinates.1
    have same := congrArg (fun path : Branch.Path => path.state.height) (suffix_empty history.spine.suffix empty)
    exact (Nat.ne_of_gt positive) (height.symm.trans (same.trans genesisHeight))
  have activation : ActivationCut (embed replay.controller.active.state) := by
    change replay.controller.active.state.profile.consensus.activations.nu8 =
      some (replay.controller.active.state.height + 1)
    rw [history.spine.profile, deployment, height, scheduled]
  simp only [NU8Acceptance.startup, loop_pure_bind]
  obtain ⟨bytes,v,random,hv⟩ := service.entropy u hu
  let session := bytes.toUInt64LE!.toNat
  obtain ⟨batch,w,owner,hw⟩ := service.batch session v hv
  obtain ⟨p,z,modern,hz⟩ := service.providers setup established batch w hw
  obtain ⟨reader,a,opened,ha⟩ := service.reader z hz
  have reached : RuntimeOpened options paths setup headerCommand deadline limits oldLimit p reader session a :=
    ⟨u,v,w,z,bytes,batch,rfl,random,owner,modern,opened⟩
  have frames := service.frames setup replay replayed p reader session a reached ha
  have served := serve_activation frames (UInt64.toNat_lt _) activation
  refine At.bind (p := fun b t => b = bytes ∧ t = v) ⟨bytes,v,random,rfl,rfl⟩ ?_
  rintro _ _ ⟨rfl,rfl⟩
  refine At.bind (p := fun b t => b = batch ∧ t = w) ⟨batch,w,owner,rfl,rfl⟩ ?_
  rintro _ _ ⟨rfl,rfl⟩
  refine At.bind (p := fun providers t => providers = p ∧ t = z) ⟨p,z,modern,rfl,rfl⟩ ?_
  rintro _ _ ⟨rfl,rfl⟩
  rw [action]
  apply preserveFinally (p := fun returned t => live t ∧
    InstalledActivation m replay.controller.active.state source i returned)
  · simp only [← loop_bind_assoc]
    refine At.bind (p := fun r t => r = reader ∧ t = a) ⟨reader,a,opened,rfl,rfl⟩ ?_
    rintro _ _ ⟨rfl,rfl⟩
    exact served
  · intro _ t h
    exact (service.close setup _ reader session a reached t h.1).weaken fun _ _ _ =>
      ⟨setup,replay,replayed,history,nonempty,h.2⟩

end Zcash.Runtime.NU8Capacity.AcceptanceWorker
