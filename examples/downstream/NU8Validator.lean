import Zcash.Validator.NU8.Proofs

namespace Downstream.NU8Validator

open Zcash.Validator.NU8

private def checkOriginal (h : Handle) (parent : Retained)
    (raw : Zcash.Chain.Historical.Branch.Input) (budget : Nat := 1) : IO (Except Error Retained) := do
  match ← receive h parent raw with
  | .error e => return .error e
  | .ok occurrence => validate h occurrence budget

private def advanceAt (h : Handle) (parent : Retained) (raw : Zcash.Chain.Historical.Branch.Input) :
    ExceptT Error IO Publication := do
  let _ ← ExceptT.mk (checkOriginal h parent raw)
  let choice ← ExceptT.mk (nominate h)
  ExceptT.mk (install h choice)

private def withGenesis (config : Config) (genesis : ByteArray)
    (client : Handle → IO (Except Error α)) : IO (Except Error α) := do
  match ← openGenesis config genesis with
  | .error e => return .error e
  | .ok h =>
    try client h
    finally discard (close h)

def fromGenesis (config : Config) (genesis raw : ByteArray) (receivedAt : Nat) : IO (Except Error Publication) :=
  withGenesis config genesis fun h => (do
    let parent ← ExceptT.mk (current h)
    advanceAt h parent ⟨raw,receivedAt⟩ : ExceptT Error IO Publication).run

/-- Continue with a new original at the actually installed rank, not the
rank most recently validated. A second refusal does not erase the first
publication or its owner accounting. -/
def fromGenesisTwice (config : Config) (genesis : ByteArray) (first next : Zcash.Chain.Historical.Branch.Input) :
    IO (Except Error (Publication × Option (Except Error Publication))) :=
  withGenesis config genesis fun h => (do
    let parent ← ExceptT.mk (current h)
    let published ← advanceAt h parent first
    if !published.committed then return (published,none)
    let result ← liftM ((do
      let parent ← ExceptT.mk (retained h published.installed.rank)
      advanceAt h parent next : ExceptT Error IO Publication).run)
    return (published,some result) : ExceptT Error IO _).run

/-- Keep the typed rejection and post-attempt owner snapshot. Retry from
    the refreshed incumbent capability on the same handle. A failed sink
    is reflected in delivery, not in the committed publication flag. -/
def rejectThenContinue (h : Handle) (bad healthy : Zcash.Chain.Historical.Branch.Input)
    (sink : Publication → IO Unit) : IO (Except Error (Option (Error × Observation × Publication))) :=
  (do
    let parent ← ExceptT.mk (current h)
    match ← liftM (checkOriginal h parent bad) with
    | .ok _ => return none
    | .error cause@(.rejected (.modern _)) =>
      let postAttempt ← ExceptT.mk (observe h)
      let refreshed ← ExceptT.mk (retained h parent.rank)
      let published ← advanceAt h refreshed healthy
      let delivered ← liftM (published.deliver sink)
      return some (cause,postAttempt,delivered)
    | .error other => throw other : ExceptT Error IO _).run

open Zcash.Validator.NU8.Proofs

open Zcash.Experimental.NU8 Acceptance
open Zcash.Runtime Zcash.Runtime.NU8SourceSupply Zcash.Runtime.NU8SourceOpening
open Zcash.Runtime.NU8AcceptanceSession Zcash.Runtime.NU8Capacity
open Zcash.Runtime.NU8Capacity.SourceHistorical (OriginalPrefix)
open Zcash.Validation.Historical.Ironwood
open Zcash.Validator.NU8Worker (Nominated TurnAccess TurnUnlock)
open Zcash.Runtime.NU8Capacity.Selection
open Zcash.Experimental.NU8.Selection (Tip findTip parentAt ticket)
open Zcash.Experimental.NU8.Resources.RouteCapacity
open Zcash.Runtime.NU8AttemptCapacity (Effects)
open Zcash.Validator.NU8.Opening (RetainedFor ReceiveAccess Receivable Received)

/-- Starting the public validator yields a source cut at the actual founding
state, with the original deployment and its authenticated local keys. -/
theorem openRoot {config : Config} {sdk genesis live s}
    (deployment : DeploymentSource sdk config.profile genesis config.legacyH600 (some 0))
    (execution : config.execution = .local sdk) (keys : Historical.BranchProbe.RawLocalOpening.KeySource)
    (room : Zcash.Validator.NU8.Opening.BudgetFits config)
    (host : Zcash.Validator.NU8.Opening.GenesisHost live) (initial : live s)
    (residual : Meaning) (recipes : SourcePlan) :
    At (openGenesis config genesis) s fun result t => live t ∧
      ∃ h state root, result = .ok h ∧ Zcash.Validator.NU8.Opening.Installed h state t ∧
        SelectorHistory (concreteMeaning keys.sapling residual) recipes root (fun _ => False) state.session.book ∧
        ∀ spool, ∃ selected : LocalSelectorProfile (concreteMeaning keys.sapling residual)
          (Zcash.Validator.NU8.Proofs.endpointFor state spool),
          selected.sapling = keys.sapling ∧ selected.modern.keys = keys.sapling := by
  refine (openGenesis_complete (check := LocalDecision.check) deployment execution keys room host initial).weaken ?_
  rintro _ _ ⟨alive,h,rfl,opened⟩
  obtain ⟨state,root,installed,cut,profiles,_⟩ := opened.sourceCut residual recipes (fun _ => False)
  exact ⟨alive,h,state,root,rfl,installed,cut,fun spool => by
    obtain ⟨profile,_,historical,modern,_,_⟩ := profiles spool
    exact ⟨profile,historical,modern⟩⟩

-- This is the same checkOriginal used by the executable client.
theorem checkOriginal_fromSource {h : Handle} {before : Zcash.Validator.NU8Core.Live} {parent : Tip}
    {token raw s receivedAt budget m recipes root paid live deterministic host}
    (cut : SelectorHistory m recipes root paid before.session.book)
    (bound : RetainedFor h before parent token) (found : findTip before.session.book parent.rank = some parent)
    (fresh : Zcash.Chain.Historical.Selection.first before.session.book.journal ⟨parent.rank,raw⟩ = none)
    (range : Receivable raw) (wire : ReceiveAccess h before parent.rank raw s receivedAt)
    (room : 0 < budget)
    (operating : ∀ after x, Received h before after parent.rank raw x →
      ∃ (spool : Report.Attempts) (entry : World) (price : Vector)
        (profile : LocalSelectorProfile m (Zcash.Validator.NU8.Proofs.endpointFor after spool))
        (effects : Effects after.modern live),
        LocalSelectorCandidate (Zcash.Validator.NU8.Proofs.endpointFor after spool) m recipes profile
          deterministic effects host after.session.book budget paid (parentAt after.session.book parent) (request x) entry price ∧
        Covers host price ∧ CheckAccess h after x spool receivedAt entry ∧ live entry ∧
        CheckExit h after x budget spool entry live) :
    At (checkOriginal h token raw budget) s fun result t => live t ∧
      ∃ r afterReceive x spool entry afterCheck, result = .ok r ∧ r.source = some raw ∧
        Received h before afterReceive parent.rank raw x ∧
        CheckedSource h afterReceive x budget spool m recipes root paid entry t r afterCheck := by
  have within := cut.rankBound parent (List.mem_of_find?_eq_some found)
  unfold checkOriginal
  apply (receive_complete bound within range wire).bind
  rintro _ _ ⟨rfl,after,x,rfl,got,_⟩
  obtain ⟨spool,entry,_,_,_,source,funded,access,alive,release⟩ := operating after x got
  exact (validate_received_complete cut got found fresh range source room funded access alive release).weaken
    fun _ _ ⟨alive,r,afterCheck,ok,original,checked⟩ =>
      ⟨alive,r,after,x,spool,entry,afterCheck,ok,original,got,checked⟩

theorem installThenReceive {h : Handle} {before : Zcash.Validator.NU8Core.Live} {choice : Ticket}
    {winner parent : Tip} {capacity budget spool s entry m recipes root paid live deterministic host source}
    {profile : LocalSelectorProfile m (Zcash.Validator.NU8.Proofs.endpointFor before spool)}
    {effects : Effects before.modern live}
    (cut : SelectorHistory m recipes root paid before.session.book)
    (picked : Zcash.Experimental.NU8.Selection.nominate before.session.book = .ok winner)
    (nomination : Nominated before (ticket before.session.book winner) choice)
    (room : (ticket before.session.book winner).required ≤ capacity.getD (ticket before.session.book winner).required)
    (plan : LocalSelectorReplacement (Zcash.Validator.NU8.Proofs.endpointFor before spool) m recipes profile
      deterministic effects host before.session.book winner (budget.getD (ticket before.session.book winner).required)
      paid root "" entry)
    (valid : plan.intent = .complete)
    (access : InstallAccess h before choice spool s entry) (initial : live entry)
    (release : InstallExit h before winner (budget.getD (ticket before.session.book winner).required) spool entry live)
    (kept : findTip before.session.book parent.rank = some parent) (range : Receivable source)
    (onReturn : ∀ p after exit, InstalledSource h before winner
      (budget.getD (ticket before.session.book winner).required) spool m recipes root paid entry exit p after →
      ∃ read middle finish, TurnAccess h after exit read ∧ TurnUnlock h read middle ∧
        ReceiveAccess h after parent.rank source middle finish) :
    At (install h choice budget capacity) s fun result exit =>
      ∃ p after token middle, result = .ok p ∧
        InstalledSource h before winner (budget.getD (ticket before.session.book winner).required)
          spool m recipes root paid entry exit p after ∧
        retained h parent.rank exit = .ok (.ok token) middle ∧
        At (receive h token source) middle (fun response _ =>
          ∃ next x, response = .ok x ∧ Received h after next parent.rank source x) := by
  refine (install_complete cut picked nomination room plan valid access initial release).weaken ?_
  rintro _ _ ⟨_,p,after,rfl,published⟩
  obtain ⟨read,middle,finish,access,unlock,receive⟩ := onReturn p after _ published
  obtain ⟨token,lookup,received⟩ := published.receiveRetained kept range access unlock receive
  exact ⟨p,after,token,middle,rfl,published,lookup,received.weaken fun _ _ ⟨_,next,x,ran,got,_⟩ =>
    ⟨next,x,ran,got⟩⟩

/-- The actual refusal retires the submitted ordinal. The same handle can
    then receive and check a healthy original using the returned source cut. -/
theorem lateRefusalThenCheck {h : Handle} {before : Zcash.Validator.NU8Core.Live} {x : Submission} {parent : Tip}
    {budget retryBudget spool s entry m recipes root paid live host healthy deterministic}
    (profile : LocalSelectorProfile m (Zcash.Validator.NU8.Proofs.endpointFor before spool))
    (effects : Effects before.modern live)
    (own : Zcash.Validator.NU8Worker.SubmissionOwner x before)
    (prior : SelectorHistory m recipes root paid before.session.book)
    (entered : Zcash.Experimental.NU8.Selection.checkedAt before.session.book
      (Zcash.Experimental.NU8.Selection.owner before.session.book) (request x) = .ok parent)
    (bad : LocalSelectorLateRejection (Zcash.Validator.NU8.Proofs.endpointFor before spool) live
      (before.session.book.current.generation + budget) (parentAt before.session.book parent)
      (request x) entry (host .attemptSpoolBytes))
    (funded : Covers host bad.need) (access : CheckAccess h before x spool s entry) (initial : live entry)
    (release : RefusedExit h before spool entry live bad.why)
    (known : findTip before.session.book parent.rank = some parent) (range : Receivable healthy)
    (fresh : Zcash.Chain.Historical.Selection.first before.session.book.journal ⟨parent.rank,healthy⟩ = none)
    (room : 0 < retryBudget)
    (onReturn : ∀ after exit, RefusedSource h before x budget spool m recipes root paid entry exit bad.why after →
      ∃ read middle finish, TurnAccess h after exit read ∧ TurnUnlock h read middle ∧
        ReceiveAccess h after parent.rank healthy middle finish)
    (onHealthy : ∀ after exit finish next y,
      RefusedSource h before x budget spool m recipes root paid entry exit bad.why after →
      Received h after next parent.rank healthy y →
      ∃ (retrySpool : Report.Attempts) (retryEntry : World) (price : Vector)
        (profile : LocalSelectorProfile m (Zcash.Validator.NU8.Proofs.endpointFor next retrySpool))
        (effects : Effects next.modern live),
        LocalSelectorCandidate (Zcash.Validator.NU8.Proofs.endpointFor next retrySpool) m recipes profile
          deterministic effects host next.session.book retryBudget paid (parentAt next.session.book parent)
          (request y) retryEntry price ∧
        Covers host price ∧ CheckAccess h next y retrySpool finish retryEntry ∧ live retryEntry ∧
        CheckExit h next y retryBudget retrySpool retryEntry live) :
    At (validate h x budget []) s (fun result exit =>
      result = .error (Zcash.Validator.NU8Core.modernError bad.why) ∧
      ∃ after cap middle, RefusedSource h before x budget spool m recipes root paid entry exit bad.why after ∧
        retained h parent.rank exit = .ok (.ok cap) middle ∧
        At (checkOriginal h cap healthy retryBudget) middle (fun response t => live t ∧
          ∃ next y retrySpool retryEntry accepted afterCheck, response = .ok accepted ∧ accepted.source = some healthy ∧
            Received h after next parent.rank healthy y ∧
            CheckedSource h next y retryBudget retrySpool m recipes root paid retryEntry t accepted afterCheck)) := by
  apply (validate_late_refuses profile effects own prior entered bad funded access initial release).weaken
  rintro _ _ ⟨_,classified,after,failed⟩
  obtain ⟨read,middle,finish,access,unlock,recv⟩ := onReturn after _ failed
  obtain ⟨cap,lookup,received⟩ := failed.ancestry.receiveRetained failed.history known range access unlock recv
  refine ⟨classified,after,cap,middle,failed,lookup,?_⟩
  have found : findTip after.session.book parent.rank = some parent := by
    simpa only [findTip,failed.ancestry.tips] using known
  have fresh' : Zcash.Chain.Historical.Selection.first after.session.book.journal ⟨parent.rank,healthy⟩ = none := by
    rw [failed.cut]
    exact fresh
  unfold checkOriginal
  apply received.bind
  rintro _ receivedAt ⟨sameWorld,next,y,rfl,got,_⟩
  subst receivedAt
  obtain ⟨retrySpool,retryEntry,_,_,_,source,funded,access,alive,release⟩ := onHealthy after _ finish next y failed got
  exact (validate_received_complete failed.history got found fresh' range source room funded access alive release).weaken
    fun _ _ ⟨alive,accepted,afterCheck,ok,original,checked⟩ =>
      ⟨alive,next,y,retrySpool,retryEntry,accepted,afterCheck,ok,original,got,checked⟩

open Zcash.Runtime.NU8Capacity.AcceptanceWorker (InstallCell)

/-- Two original candidates and an old-generation resume exercise the live
acceptance loop. The original command syntax yields the decoder facts;
the stale middle command has no validator or owner reservation premise. -/
theorem serveStaleTrio {cfg : NU8AcceptanceSession.Context}
    {start : Acceptance.Retained.Controller} {a b x y origin residual live deterministic provisioned
      first stale last firstBytes staleBytes lastBytes}
    {profile : Selected cfg.providers}
    (firstSyntax : TrioWire.CandidateSyntax false first start.session start.generation a)
    (staleSyntax : TrioWire.CandidateSyntax true stale start.session start.generation a)
    (lastSyntax : TrioWire.CandidateSyntax false last start.session (start.generation+1) b)
    (chosen : cfg.action = some LocalDecision.check)
    (effects : ∀ remaining, Effects cfg.providers (live remaining))
    (firstValid : Valid profile residual start.active.state.view start.generation a x)
    (lastValid : ∀ trees mmr, SourceHistory.Canonical (concreteMeaning profile.keys residual)
      start.active.state.view start.generation a x trees mmr →
      Valid profile residual ((x.fill trees mmr).after start.active.state.view) (start.generation+1) b y)
    (firstOperating :
      let wire := TrioWire.ofSyntax firstBytes staleBytes lastBytes firstSyntax staleSyntax lastSyntax
      let m := concreteMeaning profile.keys residual
      ∀ attempts entry,
        TurnEntry cfg (expected m cfg.providers.scripts.pq.identity (TrioWire.script start x y)) wire.start origin
          wire.start (.ok (.change [] [a]),wire.firstBytes,none) wire.frames.tail attempts entry →
        live wire.frames.tail entry →
        TrioWire.Operating cfg LocalDecision.check m deterministic provisioned (effects wire.frames.tail)
          start a x attempts entry)
    (lastOperating :
      let wire := TrioWire.ofSyntax firstBytes staleBytes lastBytes firstSyntax staleSyntax lastSyntax
      let m := concreteMeaning profile.keys residual
      ∀ (ok : TrioWire.FirstReady start a) attempts entry,
        TurnEntry cfg (expected m cfg.providers.scripts.pq.identity (TrioWire.script start x y)) wire.start origin
          (wire.continued ok) (.ok (.change [] [b]),wire.lastBytes,none) [] attempts entry →
        live [] entry →
        TrioWire.Operating cfg LocalDecision.check m deterministic provisioned (effects [])
          (RetainedCore.install ok) b y attempts entry)
    (host : NU8AcceptanceSession.Host cfg live)
    (owned : ∀ (cell : InstallCell) value frames s t,
      (IO.mkRef value : IO InstallCell) s = .ok cell t → (host.refs frames).owns cell)
    (ready : live (TrioWire.ofSyntax firstBytes staleBytes lastBytes firstSyntax staleSyntax lastSyntax).frames origin) :
    let wire := TrioWire.ofSyntax firstBytes staleBytes lastBytes firstSyntax staleSyntax lastSyntax
    At (NU8Acceptance.serve cfg.providers cfg.action id cfg.label cfg.replay cfg.past start cfg.reader cfg.execution)
      origin (fun returned t => live [] t ∧
        ∃ (first : TrioWire.FirstReady start a) (last : TrioWire.LastReady b first)
          (cell : InstallCell) (entry eof : World),
          TrioWire.Trace cfg (concreteMeaning profile.keys residual) x y wire cell entry (wire.finished last) eof ∧
            returned = RetainedCore.install last) := by
  let wire := TrioWire.ofSyntax firstBytes staleBytes lastBytes firstSyntax staleSyntax lastSyntax
  have sources := wire.sources chosen (concreteMeaning.operations profile.keys residual) effects
    firstValid lastValid firstOperating lastOperating
  exact (serve_local_complete sources host owned ready).weaken
    fun _ _ ⟨alive,recorded⟩ => ⟨alive,wire.completed recorded⟩

/-- The selected realization is produced at the original parent, input,
generation and session. No decoded rows or verdicts are required here. -/
theorem realized {p residual parent generation raw i} {profile : Selected p}
    (edge : Valid profile residual parent generation raw i) (session : Nat) :
    ∃ plan, NU8SelectedEvidence.Realization (concreteMeaning profile.keys residual)
      p.localSapling (some LocalDecision.check) plan := by
  obtain ⟨_,_,plan,_,_,_,ready,_⟩ := realize edge session
  exact ⟨plan,ready⟩

/-- The real worker consumes all supported frames, including refused
commands. The host supplies reached operations, not a successful prefix. -/
theorem serve {startup profileBytes genesis live paths lines headerCommand deadline limits oldLimit
    frames s workers frameBytes spendBatch legacy sdk provisioned}
    (opening : LocalOpening startup sdk profileBytes genesis legacy none live) (residual : Meaning)
    (original : ∀ setup, (opening.worker workers frameBytes spendBatch).Established setup →
      OriginalPrefix setup lines sdk opening.keys.sapling opening.keys.phgr opening.keys.groth16)
    (history : PrefixHost opening
      (opening.originalSource (concreteMeaning.operations opening.keys.sapling residual) original) paths)
    (effects : LocalOpeningHost (opening.worker workers frameBytes spendBatch) spendBatch)
    (script : Script) (deterministic : Retained.Controller → Prop)
    (operating : LocalRuntime (opening.worker workers frameBytes spendBatch) paths
      (concreteMeaning opening.keys.sapling residual) lines headerCommand deadline limits oldLimit provisioned frames
      (ActionRules.concrete _) script deterministic) (initial : live s) :
    let m := concreteMeaning opening.keys.sapling residual
    At (NU8Acceptance.runWorker
        (NU8Acceptance.localWorkerOptions startup LocalDecision.check workers frameBytes spendBatch legacy)
        paths id .historical headerCommand deadline limits oldLimit) s
      (WorkerSession (opening.worker workers frameBytes spendBatch) m lines paths headerCommand deadline limits oldLimit
        frames (fun cfg => expected m cfg.providers.scripts.pq.identity script)) :=
  runWorker_original_complete opening (concreteMeaning.operations opening.keys.sapling residual) original history
    effects provisioned script deterministic operating initial

end Downstream.NU8Validator
