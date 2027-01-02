import Zcash.Runtime.Historical.LocalHistorySelected

namespace Zcash.Runtime.Historical.BranchProbe.LocalHistory

open WorkerReplay WorkerPublication WorkerAttempt WorkerAuthorization WorkerDocument WorkerSelected WorkerActor
open LocalDelivery (Capacity TreeFunded pathBacking)
open Zcash.Chain.Historical.Branch Zcash.Chain.Historical.Selection
open Zcash.Validation.Historical Zcash.Validation.Historical.Ironwood
open Zcash.Runtime.Report Zcash.Runtime.ReportRefinement

private abbrev Concrete := WorkerLocalExecution.interpretations

/-- Validity and indexed evidence for the actual eligible entries. The
stored job shapes determine what is discarded on retained replay, and
stored headers determine work; neither replaces fresh source validation. -/
structure RetainedSource (sdk : JoinSplitPlan.Ed25519Deployment) (providers : Providers)
    (root : State) (book : Book) : Prop where
  rootInvariant : StateInvariant root
  rootWork : GenesisWork root root.chainWork
  incumbent : SourceSpine (LocalSource.Allowed sdk) root book.current.active
  contenders : ∀ t ∈ eligible book, SourceSpine (LocalSource.Allowed sdk) root t.path ∧
    ∀ e ∈ t.path.records, LocalProofObserved Concrete LocalDecision.check .fullLocal providers.localSapling e

private def ReplaySource (sdk : JoinSplitPlan.Ed25519Deployment) (providers : Providers)
    (before : State) (x : Candidate) (after : State) : Prop :=
  LocalSource.Allowed sdk before x.source after ∧ replayReceipts providers x.receipts = []

private theorem realizeReplay {sdk providers equihash before x after}
    (selected : LocalSource.StartupSelection sdk providers) (source : ReplaySource sdk providers before x after) :
    WorkerAttempt.LocalSource Concrete providers equihash true before x after :=
  source.1.localPlanFor selected equihash source.2

/-- Source-only preparation of the retained cut and all report measurements.
Its terminal controller belongs to the quoted fresh suffix, not the
contender's earlier journal or issuance numbers. -/
structure RetainedMeasurement (sdk : JoinSplitPlan.Ed25519Deployment) (providers : Providers)
    (root : State) (book : Book) (tip : Tip) (context : AttemptContext) (equihash : Bool) where
  base : Path
  restored : rewind book.current.generation book.current.active (handles book tip) = .ok base
  common : SourceSpine (LocalSource.Allowed sdk) root base
  depth : base.records.length = cut book.current.active tip.path
  route : Itinerary (ReplaySource sdk providers) base.state (replacement book tip) tip.path.state
  attempts : AttemptMeasurement Concrete providers equihash true context ⟨base,book.current.generation⟩
    (replacement book tip) tip.path.state

/-- Derive the cut and measure every fresh row, including its stepped
controller generation, from the independently accepted original sources. -/
noncomputable def retainedMeasurement {sdk providers root book tip} (context : AttemptContext) (equihash : Bool)
    (selected : LocalSource.StartupSelection sdk providers) (source : RetainedSource sdk providers root book)
    (nominated : nominate book = .ok tip) : RetainedMeasurement sdk providers root book tip context equihash :=
  Classical.choice (show Nonempty (RetainedMeasurement sdk providers root book tip context equihash) from by
    have winner := choose_best (work := score) (rank := Tip.rank) (xs := eligible book) (nomination nominated).1
    have contender := source.contenders tip winner.1
    obtain ⟨base,restored,checked,depth,route⟩ := SourceSpine.replacement
      (source := LocalSource.Allowed sdk) (fun left right => LocalSource.Allowed.deterministic left right selected)
      source.incumbent contender.1
    have clean (x : Candidate) (mem : x ∈ replacement book tip) : replayReceipts providers x.receipts = [] :=
      replacement_receipts_empty selected.startup contender.2 mem
    have itinerary := route.withCandidates clean
    let before : Controller := ⟨base,book.current.generation⟩
    exact ⟨⟨base,restored,checked,depth,itinerary,
      measureRoute (c := before) (context := context) itinerary (realizeReplay selected)⟩⟩)

theorem RetainedMeasurement.baseInvariant {sdk providers root book tip context equihash}
    (quote : RetainedMeasurement sdk providers root book tip context equihash)
    (selected : LocalSource.StartupSelection sdk providers) (source : RetainedSource sdk providers root book) :
    StateInvariant quote.base.state :=
  quote.common.checkedInvariant selected source.rootInvariant

def RetainedMeasurement.result {sdk providers root book tip context equihash}
    (quote : RetainedMeasurement sdk providers root book tip context equihash) : Result :=
  let current : Controller := ⟨quote.attempts.terminal.active,book.current.generation + max (replacement book tip).length 1⟩
  ⟨{book with current},.published,(replacement book tip).length,none⟩

def RetainedMeasurement.rows {sdk providers root book tip context equihash}
    (quote : RetainedMeasurement sdk providers root book tip context equihash) : CommandRows :=
  let outcome := historicalOutcome context.invocation context.owner context.operation
  let decision := SelectionDecisionTrace.canonical book.current outcome (publishTransition (ticket book tip) quote.result)
  ⟨quote.attempts.rows,decision.fragments⟩

/-- Existing notices, refusal diagnostics and contender histories remain
owned by the selection registry even while constructing the private suffix.
Charge the rewind and replacement alongside the original backing. -/
def RetainedMeasurement.overhead {sdk providers root book tip context equihash}
    (quote : RetainedMeasurement sdk providers root book tip context equihash) (bytes : Nat) : Capacity :=
  let inventory := WorkerResources.selectionInventory book tip quote.base
  let retained := book.notices.foldl (fun n (_, notice) => n + 1 + notice.source.raw.size)
    (pathBacking book.current.active + book.refusals.length)
  let retained := book.tips.foldl (fun n candidate => n + 1 + pathBacking candidate.path) retained
  { commandOverhead (retained + inventory.undo + inventory.replay) bytes (quote.rows.quota bytes) with
    work := inventory.tips + inventory.incumbent + inventory.contenderSlots + inventory.undo
    diagnostics := 1 }

def RetainedMeasurement.need {sdk providers root book tip context equihash}
    (quote : RetainedMeasurement sdk providers root book tip context equihash) (bytes : Nat) : Capacity :=
  (quote.overhead bytes).serial (Capacity.total quote.attempts.costs)

theorem RetainedMeasurement.spool {sdk providers root book tip context equihash}
    (quote : RetainedMeasurement sdk providers root book tip context equihash) (bytes : Nat) :
    (quote.need bytes).spool = quote.rows.quota bytes := by
  change quote.rows.quota bytes + (Capacity.total quote.attempts.costs).spool = _
  rw [quote.attempts.quote.spool,Nat.add_zero]

theorem RetainedMeasurement.output_fits {sdk providers root book tip context equihash capacity}
    (quote : RetainedMeasurement sdk providers root book tip context equihash)
    (funded : (quote.need 0).Covers capacity) :
    fragmentBytes quote.rows.fragments ≤ capacity.output := by
  rw [quote.rows.fragments_extent]
  simpa only [RetainedMeasurement.overhead,commandOverhead,Nat.sub_zero] using funded.split.1.2.2.2.2.2.2

/-- Reserving one byte less can still pay for the private replay but
cannot pay for its mandatory decision. Failure to acknowledge that
decision is not a consensus refusal or a public state installation. -/
theorem RetainedMeasurement.decision_short {sdk providers root book tip context equihash}
    (quote : RetainedMeasurement sdk providers root book tip context equihash) (bytes : Nat)
    (nonempty : 0 < fragmentBytes quote.rows.decision) :
    let need := quote.need bytes
    quote.rows.attempts.foldl rowCharge bytes ≤ need.spool - 1 ∧
      ¬ need.Covers { need with spool := need.spool - 1 } := by
  have positive : 0 < (quote.need bytes).spool := by
    rw [quote.spool]
    unfold CommandRows.quota rowCharge charge
    omega
  refine ⟨?_,Capacity.spool_short positive⟩
  rw [quote.spool]
  unfold CommandRows.quota rowCharge charge
  omega

/-- The selected retained worker returns exactly the source-measured fresh
result, with established work/tie policy and a nonrefundable attempt spool.
The final decision row is computed from this result before output; the
caller supplies only its quota and (at the next stage) physical storage. -/
theorem choose_retained {sdk providers root book tip s job bytes context spool failed equihash live} {capacity : Capacity}
    (selected : LocalSource.StartupSelection sdk providers) (host : LocalDelivery.Host providers live)
    (source : RetainedSource sdk providers root book) (nominated : nominate book = .ok tip)
    (initial : let quote := retainedMeasurement context equihash selected source nominated
      TreeFunded providers live .ready ⟨quote.base,book.current.generation⟩ (replacement book tip) job bytes s)
    (issuances : (replacement book tip).length ≤ WorkerResources.availableJobs HistoryStaged.jobBound job)
    (funded : ((retainedMeasurement context equihash selected source nominated).need bytes).Covers capacity)
    (storage : QuotedStorage providers live context spool failed capacity.spool
      (attemptWith providers (book.current.generation + (replacement book tip).length)
        (configured providers equihash true))) :
    let quote := retainedMeasurement context equihash selected source nominated
    let origin := ReplayOrigin.selected book tip job bytes s
    let checker := attemptWith providers origin.limit (configured providers equihash true)
    let ready := QuotedReady Concrete providers equihash true live context origin quote.rows quote.attempts.costs
      (capacity.spend (quote.overhead bytes)) quote.attempts.terminal
    let choose := chooseRetained providers (configured providers equihash false) (persistAttempt context spool failed)
      origin.limit book (ticket book tip)
    At choose s (fun out t => out = quote.result ∧ out.status = .published ∧
      book.current.generation < out.book.current.generation ∧ Matches out.book.current.active tip.path ∧
      Greatest book.tips book.limits book.current.active tip ∧ StateInvariant out.book.current.active.state ∧
      SourceSpine (LocalSource.Allowed sdk) root out.book.current.active ∧
      AttemptReady ready HistoryStaged.jobBound origin quote.rows checker context spool failed
        (origin.terminal out.book.current.active) [] (job + origin.blocks.length)
        (quote.rows.attempts.foldl rowCharge bytes) t ∧
      ∃ fresh, Suffix quote.base fresh out.book.current.active ∧
        fresh.map Edge.source = (replacement book tip).map Candidate.source ∧
        ∀ e ∈ fresh, Observed Concrete providers e) := by
  let quote := retainedMeasurement context equihash selected source nominated
  let origin := ReplayOrigin.selected book tip job bytes s
  let delivery : LocalDelivery.Selection LocalDecision.check sdk providers :=
    ⟨selected.startup,selected.script,selected.challenge,_,selected.sapling⟩
  have concrete : LocalDelivery.Meaning Concrete := ⟨rfl,rfl,rfl,rfl⟩
  have step : CheckedDelivery (LocalLive (TreeFunded providers live) (quote.rows.quota bytes) .ready)
      (fun input => LocalLive (TreeFunded providers live) (quote.rows.quota bytes) (.checked input))
      (ReplaySource sdk providers) (fun _ => True) origin.limit
      (attemptWith providers origin.limit (configured providers equihash true)) :=
    LocalDelivery.checked_from delivery concrete host (realizeReplay selected)
  have checked := checkedDelivery_project (source := LocalSource.Allowed sdk)
    (checkedDelivery_configured (.ofStartup selected.startup) selected.startup.sprout step) (fun proof => proof.1)
  have attemptsFit : quote.rows.attempts.foldl rowCharge bytes ≤ (quote.overhead bytes).spool :=
    Nat.le_add_right _ _
  obtain ⟨out,t,ran,ok,count,after,active,generation,alive,fresh,path,rawOrder,seen⟩ :=
    measured_cut (origin := origin) (rows := quote.rows) (terminal := quote.attempts.terminal)
      delivery concrete host quote.restored quote.route quote.attempts.quote checked initial issuances attemptsFit funded storage
  obtain ⟨other,cut,sameLen,commonOriginals⟩ := common_cut_of_spine ⟨root,_,source.incumbent.records⟩ tip
  have same := Except.ok.inj (cut.symm.trans quote.restored)
  subst other
  have matchTip : Matches out.published.active tip.path :=
    ⟨(suffix_originals path).trans ((congrArg (originals quote.base ++ ·) rawOrder).trans commonOriginals),
      after.symm ▸ ConsensusEq.refl _⟩
  have winner := choose_best (work := score) (rank := Tip.rank) (xs := eligible book) (nomination nominated).1
  have best := greatest_of_eligible_work (fun t mem =>
    let entry := source.contenders t mem
    entry.1.work source.rootWork entry.2) (nomination nominated).1
  have cont := source.contenders tip winner.1
  have invariant : StateInvariant tip.path.state := invariant_of_suffix cont.1.records source.rootInvariant
    (fun e mem => cont.2 e (List.mem_reverse.mp mem))
  have positive : book.current.generation < out.published.generation := by
    rw [generation]
    have maxPos := Nat.le_max_right (replacement book tip).length 1
    change book.current.generation < book.current.generation + max (replacement book tip).length 1
    omega
  have resultEq : out.published = quote.result.book.current := by
    change Controller.mk out.published.active out.published.generation =
      Controller.mk quote.attempts.terminal.active (book.current.generation + max (replacement book tip).length 1)
    rw [active,generation]
    rfl
  dsimp only
  rw [chooseRetained, publishM]
  simp only [nominated, ↓reduceIte]
  apply bind_at ran
  apply At.pure
  have finished : finish book tip out = ⟨{book with current := out.published},.published,out.progress,none⟩ := by
    simp only [finish,ok,matchTip,↓reduceIte]
  rw [finished]
  refine ⟨?_,rfl,positive,matchTip,best,after.symm ▸ invariant,
    quote.common.extend path (fun e mem => (seen e mem).1),alive,fresh,path,rawOrder,fun e mem => (seen e mem).2⟩
  rw [resultEq,count]
  rfl

/-- The measured decision consumes a separate final append. This is the
commit boundary: successful private replay alone does not install the
selected book in the actor. -/
theorem seal_retained {sdk providers root tip s job bytes context spool failed equihash live frame} {capacity : Capacity}
    {run : SelectionProbe.Session}
    (selected : LocalSource.StartupSelection sdk providers) (host : LocalDelivery.Host providers live)
    (source : RetainedSource sdk providers root run.book) (nominated : nominate run.book = .ok tip)
    (command : PublishCommand run frame (ticket run.book tip) none)
    (unique : ∀ t ∈ run.book.tips, t.rank = tip.rank → t = tip)
    (operation : context.operation = some "workPublish")
    (initial : let quote := retainedMeasurement context equihash selected source nominated
      TreeFunded providers live .ready ⟨quote.base,run.book.current.generation⟩ (replacement run.book tip) job bytes s)
    (issuances : (replacement run.book tip).length ≤ WorkerResources.availableJobs HistoryStaged.jobBound job)
    (funded : ((retainedMeasurement context equihash selected source nominated).need bytes).Covers capacity)
    (storage : QuotedStorage providers live context spool failed capacity.spool
      (attemptWith providers (run.book.current.generation + (replacement run.book tip).length)
        (configured providers equihash true)))
    (decisionHost :
      let quote := retainedMeasurement context equihash selected source nominated
      let origin := ReplayOrigin.selected run.book tip job bytes s
      ∀ t, live .ready (origin.terminal quote.result.book.current.active) [] (job + origin.blocks.length)
          (quote.rows.attempts.foldl rowCharge bytes) t →
        ∃ cursor, RowHost spool failed t (quote.rows.attempts.foldl rowCharge bytes)
          (fragmentBytes quote.rows.decision) cursor) :
    let quote := retainedMeasurement context equihash selected source nominated
    let origin := ReplayOrigin.selected run.book tip job bytes s
    let key := ticket run.book tip
    let checker := attemptWith providers origin.limit (configured providers equihash true)
    let choose := chooseRetained providers (configured providers equihash false) (persistAttempt context spool failed)
      origin.limit run.book key
    let outcome := historicalOutcome context.invocation context.owner context.operation
    At (sealSelected spool failed (WorkerServed.dispatch providers equihash context spool failed run frame)
      (selectionEvidence run.book.current (some run) context.operation outcome)) s (fun sealed t =>
      sealed = (publishTransition key quote.result,true) ∧
      (selectedInstall run.book.current (some run) sealed.1 sealed.2).controller = quote.result.book.current ∧
      (selectedInstall run.book.current (some run) sealed.1 sealed.2).selection = some ⟨quote.result.book,none⟩ ∧
      Matches quote.result.book.current.active tip.path ∧
      Greatest run.book.tips run.book.limits run.book.current.active tip ∧ StateInvariant quote.result.book.current.active.state ∧
      Returned choose quote.result ∧ SelectedAcknowledged origin quote.rows checker context spool failed run key outcome
        choose quote.result t ∧
      ∃ fresh, Suffix quote.base fresh quote.result.book.current.active ∧
        fresh.map Edge.source = (replacement run.book tip).map Candidate.source ∧
        ∀ e ∈ fresh, Observed Concrete providers e) := by
  let quote := retainedMeasurement context equihash selected source nominated
  let origin := ReplayOrigin.selected run.book tip job bytes s
  let key := ticket run.book tip
  let checker := attemptWith providers origin.limit (configured providers equihash true)
  let choose := chooseRetained providers (configured providers equihash false) (persistAttempt context spool failed)
    origin.limit run.book key
  let ready := QuotedReady Concrete providers equihash true live context origin quote.rows quote.attempts.costs
    (capacity.spend (quote.overhead bytes)) quote.attempts.terminal
  let outcome := historicalOutcome context.invocation context.owner context.operation
  have chosen := choose_retained selected host source nominated initial issuances funded storage
  have physical : SelectedDecisionStorage (AttemptReady ready HistoryStaged.jobBound origin quote.rows checker context spool failed)
      origin quote.rows spool failed run key outcome choose := by
    intro result t priorBytes row ran liveCut published documented
    obtain ⟨actual,w,returned,same,_⟩ := chosen
    have resultEq : result = quote.result := (EST.Out.ok.inj (ran.symm.trans returned)).1.trans same
    subst result
    obtain ⟨pending,prior⟩ := liveCut.2
    have empty : pending = [] := List.length_eq_zero_iff.mp (by simpa using prior.remaining quote.attempts.quote.length)
    subst pending
    have extent := acknowledged_attempt_bytes (rows := quote.rows) prior rfl quote.attempts.quote.length
    subst priorBytes
    obtain ⟨cursor,ops⟩ := decisionHost t liveCut.1.1.1.1
    exact ⟨cursor,rfl,ops⟩
  let meaning (out : Result) (_ : WorkerReplay.World) := out = quote.result ∧
    Matches out.book.current.active tip.path ∧ Greatest run.book.tips run.book.limits run.book.current.active tip ∧
    StateInvariant out.book.current.active.state ∧
    ∃ fresh, Suffix quote.base fresh out.book.current.active ∧
      fresh.map Edge.source = (replacement run.book tip).map Candidate.source ∧ ∀ e ∈ fresh, Observed Concrete providers e
  have preparation : At choose s (fun result t =>
      result.status = .published ∧ run.book.current.generation < result.book.current.generation ∧ meaning result t ∧
      ∃ priorBytes, AttemptReady ready HistoryStaged.jobBound origin quote.rows checker context spool failed
        (origin.terminal result.book.current.active) [] (job + origin.blocks.length) priorBytes t) := by
    refine chosen.weaken ?_
    rintro out t ⟨same,published,advanced,matched,greatest,invariant,_,alive,path⟩
    exact ⟨published,advanced,⟨same,matched,greatest,invariant,path⟩,_,alive⟩
  refine (seal_chosen command unique nominated operation preparation quote.attempts.quote.length physical).weaken ?_
  rintro _ _ ⟨out,u,rfl,published,⟨eq,matched,best,invariant,path⟩,ran,ack⟩
  subst out
  obtain ⟨controller,session,_⟩ := selectedInstall_exact (run := run) (key := key) published
  exact ⟨rfl,controller,session,matched,best,invariant,ran,ack,path⟩

/-- Continue an acknowledged source-quoted publication through its actual
actor and sink. Delivery consumes the quoted replay payload and the
separately bounded frozen report; neither retries the winning suffix. -/
theorem deliver_retained {sdk providers root book tip context equihash sink snapshot ref actor spool failed
    width full select s budget} {capacity : Capacity} {acknowledged : WorkerReplay.World → Prop}
    (quote : RetainedMeasurement sdk providers root book tip context equihash)
    (funded : (quote.need 0).Covers capacity)
    (sealed : At (sealSelected spool failed select (selectionEvidence actor.controller actor.selection context.operation
      (historicalOutcome context.invocation context.owner context.operation))) s (fun out t =>
        out = (publishTransition (ticket book tip) quote.result,true) ∧ acknowledged t))
    (output : ∀ t, acknowledged t →
      sealSelected spool failed select (selectionEvidence actor.controller actor.selection context.operation
        (historicalOutcome context.invocation context.owner context.operation)) s =
        .ok (publishTransition (ticket book tip) quote.result,true) t →
      fragmentBytes quote.rows.fragments ≤ capacity.output →
      BoundedOutput sink snapshot ref actor context spool width full (publishTransition (ticket book tip) quote.result)
        t quote.rows.fragments budget) :
    At (selectedCommand sink snapshot ref actor context spool failed width full select) s (fun _ t =>
      ∃ u, acknowledged u ∧
        Delivered sink snapshot ref actor context spool width full (ticket book tip) quote.result u t quote.rows.fragments) := by
  let meaning (out : Result) (world : WorkerReplay.World) := out = quote.result ∧ acknowledged world
  have reached := sealed.weaken (next := fun out t =>
    ∃ result, out = (publishTransition (ticket book tip) result,true) ∧ result.status = .published ∧ meaning result t)
    (fun _ _ h => ⟨quote.result,h.1,rfl,rfl,h.2⟩)
  refine (deliver_chosen (budget := budget) reached (quote.output_fits funded) ?_).weaken ?_
  · rintro out t _ ⟨same,received⟩ ran fits
    subst out
    exact output t received ran fits
  · rintro _ _ ⟨out,u,_,⟨same,received⟩,delivered⟩
    exact ⟨u,received,same ▸ delivered⟩

end Zcash.Runtime.Historical.BranchProbe.LocalHistory
