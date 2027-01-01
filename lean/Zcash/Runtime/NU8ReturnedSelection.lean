import Zcash.Runtime.NU8CapacityMoney
import Zcash.Runtime.NU8ServeProof
import Zcash.Runtime.NU8HistoricalOneLine
import Zcash.Runtime.NU8AcceptanceReturn

namespace Zcash.Runtime.NU8Capacity.Selection

open Lean Zcash.Experimental.NU8 Acceptance Monetary Resources.RouteCapacity
open Zcash.Experimental.NU8.Selection
open Zcash.Experimental.NU8.Selection.LiveBook (PublishCall)
open Zcash.Experimental.NU8.Parallel.SpendBatch hiding Ticket
open Zcash.Runtime.Historical Zcash.Runtime.NU8Prefix
open Zcash.Validation.Historical Zcash.Chain.Historical
open NU8BatchPublication NU8MonetaryPublication
open NU8BatchOwner (Charge)

/-- A certified monetary cut at the actual replay parent initializes the
selector's opening spine, without another scan or a synthetic book. -/
def selectorInitialReadback {m params} (boundary : Boundary m params) (replay : Replay)
    (session : Nat) (batch : Option NU8BatchOwner.Handle) (atCut : boundary.base = replay.controller.active) :
    SelectedReadback boundary session (selectorInitial replay session batch).book.current.active := by
  change SelectedReadback boundary session ⟨⟨replay.controller.active,[]⟩,[]⟩
  rw [← atCut]
  exact ⟨.start (.historical (.here boundary))⟩

/-- The issued ledger and its actual entry cut, including visits made by
preceding frames even when they did not publish. -/
structure SelectorChargeSite where
  deployment : Deployment
  cap : Nat
  owner : OwnedSession cap
  path : owner.Coordinates
  prior : List Charge → Prop
  log : IO.Ref (Array Json)

structure SelectorChargeInputs (site : SelectorChargeSite) (e : Endpoint) (check : NU8Acceptance.ActionCheck)
    (book : Book) (key : Ticket) (budget : Nat) (origin s : World) : Prop where
  providers : e.providers = site.deployment.providers
  session : book.current.session = site.deployment.handle.session
  retained : RewindPaid site.deployment book.current.active
  eligiblePaid : ∀ tip ∈ eligible book, RewindPaid site.deployment tip.path
  priorDebits : ∃ spent, site.prior spent ∧
    (site.deployment.lock.state origin).Charges (site.deployment.lock.state s) spent
  closed : Closed site.deployment site.path
  frame : RecordedTraceFrame site.deployment (e.invocation site.log budget) (some check) e.attempts book key s
  retirement : ∀ t call a w (hit : PublishCall
      (recordedSelector site.deployment (e.invocation site.log budget) (some check) e.attempts book) book key s t call a w),
    ActionCallRetirement site.deployment (e.invocation site.log budget) check e.attempts book call a w hit.returns
  remaining : ∀ result t, publishM (e.validators (book.current.generation + budget)) book key s = .ok result t →
    OwnerContinues site.deployment t site.deployment.last

structure SelectorPaid (site : SelectorChargeSite) (e : Endpoint) (check : NU8Acceptance.ActionCheck)
    (book : Book) (key : Ticket) (budget : Nat) (origin s : World) (result : Result) (t : World) : Prop where
  providers : e.providers = site.deployment.providers
  session : book.current.session = site.deployment.handle.session
  closed : Closed site.deployment site.path
  retained : RewindPaid site.deployment result.book.current.active
  livePaid : ∀ entry ∈ LiveBook.entries book result, site.deployment.Paid entry
  debits : CumulativeDebits site.deployment (e.invocation site.log budget) (some check) e.attempts book key
    origin s t site.path site.prior

/-- Strict audit may incur debits without conditional rows. Conditional
publication must supply both the owner chronology and the separate exclusion. -/
inductive SelectorMoneyPolicy (deterministic : Prop) (e : Endpoint) (check : NU8Acceptance.ActionCheck)
    (book : Book) (key : Ticket) (budget : Nat) (origin s : World) : Prop where
  | deterministic (chosen : deterministic) (clean : ∀ tip ∈ eligible book, tip.path.image.batchEntries = [])
  | audit (chosen : deterministic) (clean : ∀ tip ∈ eligible book, tip.path.image.batchEntries = [])
      (site : SelectorChargeSite) (charge : SelectorChargeInputs site e check book key budget origin s)
  | conditional (safe : ∀ result t, publishM (e.validators (book.current.generation + budget)) book key s = .ok result t →
      ¬ TranscriptBad ((LiveBook.entries book result).map OwnedEntry.observation))
      (site : SelectorChargeSite) (charge : SelectorChargeInputs site e check book key budget origin s)

private theorem SelectorMoneyPolicy.safety {deterministic e check book key budget origin s}
    (policy : SelectorMoneyPolicy deterministic e check book key budget origin s) :
    PublicationSafety deterministic (e.validators (book.current.generation + budget)) book key s := by
  cases policy with
  | deterministic chosen clean | audit chosen clean _ _ => exact .deterministic chosen clean
  | conditional safe _ _ => exact .conditional safe

/-- The settled mode applies to the actual winner and eligible paths, not to
all validation results. Audit retains its charges even though it discharges
authorization without a conditional bad-event assumption. -/
inductive SelectorMoneySettled (deterministic : Prop) (e : Endpoint) (check : NU8Acceptance.ActionCheck)
    (book : Book) (key : Ticket) (budget : Nat) (origin s : World) (result : Result) (t : World) : Prop where
  | deterministic (chosen : deterministic) (clean : LiveBook.entries book result = [])
  | audit (chosen : deterministic) (clean : LiveBook.entries book result = [])
      (site : SelectorChargeSite) (paid : SelectorPaid site e check book key budget origin s result t)
  | conditional (safe : ¬ TranscriptBad ((LiveBook.entries book result).map OwnedEntry.observation))
      (site : SelectorChargeSite) (paid : SelectorPaid site e check book key budget origin s result t)

private theorem SelectorChargeInputs.served {e check replay installed ss line invocation key budget origin s site}
    {post : Result → World → Prop}
    (charge : SelectorChargeInputs site e check ss.book key budget origin s) (chosen : e.action = some check)
    (publication : ServedSelection e replay installed ss line invocation key budget s post) :
    ServedSelection e replay installed ss line invocation key budget s (fun r t =>
      post r t ∧ SelectorPaid site e check ss.book key budget origin s r t) := by
  apply (served_action_charges publication charge.providers chosen charge.retained charge.eligiblePaid
    charge.priorDebits charge.closed charge.frame charge.retirement charge.remaining).weaken
  rintro next _ ⟨r,t,ran,same,ok,kept,retained,paid,debits⟩
  exact ⟨r,t,ran,same,ok,kept,⟨charge.providers,charge.session,charge.closed,retained,paid,debits⟩⟩

private theorem SelectorMoneyPolicy.settle {deterministic e check replay installed ss line invocation key budget origin s}
    {post : Result → World → Prop}
    (policy : SelectorMoneyPolicy deterministic e check ss.book key budget origin s) (chosen : e.action = some check)
    (publication : ServedSelection e replay installed ss line invocation key budget s
      (fun r t => post r t ∧ (deterministic → r.book.current.active.image.batchEntries = []))) :
    ServedSelection e replay installed ss line invocation key budget s (fun r t =>
      post r t ∧ SelectorMoneySettled deterministic e check ss.book key budget origin s r t) := by
  have cleanRows : ∀ r : Result, r.book.current.active.image.batchEntries = [] →
      (∀ tip ∈ eligible ss.book, tip.path.image.batchEntries = []) → LiveBook.entries ss.book r = [] := by
    intro r clean eligibleClean
    rw [LiveBook.entries,clean,List.nil_append,List.flatMap_eq_nil_iff.mpr eligibleClean]
  cases policy with
  | deterministic yes clean =>
    apply publication.weaken
    rintro next _ ⟨r,t,ran,same,ok,kept,rows⟩
    exact ⟨r,t,ran,same,ok,kept,.deterministic yes (cleanRows r (rows yes) clean)⟩
  | audit yes clean site charge =>
    apply (charge.served chosen publication).weaken
    rintro next _ ⟨r,t,ran,same,ok,⟨kept,rows⟩,paid⟩
    exact ⟨r,t,ran,same,ok,kept,.audit yes (cleanRows r (rows yes) clean) site paid⟩
  | conditional safe site charge =>
    apply (charge.served chosen publication).weaken
    rintro next _ ⟨r,t,ran,same,ok,⟨kept,_⟩,paid⟩
    exact ⟨r,t,ran,same,ok,kept,.conditional (safe r t ran) site paid⟩

/-- Source, capacity and output duties for a reached publish line. The
pre-publication book has retained evidence; no validator or installation
success and no final accounting result is supplied. -/
structure SelectorMoneyInputs {m params} (boundary : Boundary m params) (recipes : SourcePlan)
    (deterministic : Prop) (e : Endpoint) (check : NU8Acceptance.ActionCheck) (replay : Replay)
    (installed : IO.Ref NU8Selection.Session) (ss : NU8Selection.Session) (line : String) (invocation : Nat)
    (live : World → Prop) (origin s : World) where
  tip : Tip
  budget : Nat
  host : Vector
  demand : Vector
  paid : OwnedEntry → Prop
  command : PublishCommand ss line (ticket ss.book tip) budget true
  domain : SupportedBook m recipes replay.controller.active paid ss.book tip
  owner : ss.batch = e.providers.batch
  operatorRoom : ss.capacity = none ∨ ∃ n, ss.capacity = some n ∧ host .replayEdges ≤ n
  budgetRoom : (replacement ss.book.current.active tip.path).length ≤ budget
  cover : Covers host (publicationNeed line ss.book tip demand)
  ready : ModernReady e.providers
  noConflict : (e.providers.localRedJubjub && e.providers.localSapling.isSome) = false
  actionMode : NU8AttemptCapacity.ActionMode e.providers e.action
  effects : NU8AttemptCapacity.Effects e.providers live
  registered : RegisteredInputs ss.book 0 (Zcash.Experimental.NU8.Selection.sequence ss.book.current.active)
  sources : ∀ base, rewind ss.book.current.session ss.book.current.generation ss.book.current.active
      (handles ss.book.current.active tip.path) = .ok base →
    Itinerary (e.validators (ss.book.current.generation + budget))
      (RankedHistory recipes e.receiptMode
        (HistoricalEdges e (ss.book.current.generation + budget) m live (host .attemptSpoolBytes)) e.localSprout)
      (EdgeSupply recipes e (ss.book.current.generation + budget) m deterministic effects.refs (host .attemptSpoolBytes))
      ⟨base,ss.book.current.generation,ss.book.current.session⟩ (replacement ss.book.current.active tip.path) s demand
  retained : ∀ base, rewind ss.book.current.session ss.book.current.generation ss.book.current.active
    (handles ss.book.current.active tip.path) = .ok base → deterministic → base.image.batchEntries = []
  output : ReportSupply e ss line (ticket ss.book tip) budget true s installed replay invocation host
  laws : SelectionLaws boundary (e.validators (ss.book.current.generation + budget)) (publicationInputs ss.book)
  current : SelectedSpine boundary ss.book.current.session ss.book.current.active
  eligibleSpines : ∀ t ∈ eligible ss.book, Nonempty (SelectedSpine boundary ss.book.current.session t.path)
  policy : SelectorMoneyPolicy deterministic e check ss.book (ticket ss.book tip) budget origin s

/-- Money and original-source provenance of one exact publication result,
including the contenders' separate accounting. The before-image is the
one read by the command, and the published view is not reconstructed. -/
structure SelectorMoneyResult {m params} (boundary : Boundary m params) (recipes : SourcePlan)
    (deterministic : Prop) (e : Endpoint) (check : NU8Acceptance.ActionCheck) (replay : Replay)
    (ss : NU8Selection.Session) (tip : Tip) (budget : Nat) (host demand : Vector) (ownerOrigin s : World)
    (result : Result) (t : World) : Prop where
  origin : ReportOrigin e replay ss replay.controller.active
  dispatch : PublicationDispatch m (e.validators (ss.book.current.generation + budget)) ss.book tip s demand result t
  work : ∀ axis, administrationAt ss.book tip result.progress axis + demand (.work axis) ≤ host (.work axis)
  matched : Matches result.book.current.active tip.path
  source : SourceSpine m recipes replay.controller.active result.book.current.active
  readback : ∃ current : SelectedSpine boundary ss.book.current.session ss.book.current.active,
    ∃ out : SelectedReadback boundary result.book.current.session result.book.current.active,
      PublicationReplay (e.validators (ss.book.current.generation + budget)) ss.book (ticket ss.book tip) result current out ∧
      ImageAccounting boundary result.book.current.active.image out.live
  eligibleAccounting : ∀ other ∈ eligible ss.book, ∃ live, ImageAccounting boundary other.path.image live
  settled : SelectorMoneySettled deterministic e check ss.book (ticket ss.book tip) budget ownerOrigin s result t

/-- A modern contender cannot be reported as a historical publication.
The activation cut is recovered from the actual installed readback. -/
theorem SelectorMoneyResult.activation
    {m params boundary recipes deterministic e check replay ss tip budget host demand origin s result t}
    (money : @SelectorMoneyResult m params boundary recipes deterministic e check replay ss tip budget host demand origin s result t)
    (modern : tip.path.image.recent ≠ []) :
    result.book.current.active.image.recent ≠ [] ∧ AtActivation result.book.current.active.image.past := by
  have crossed : result.book.current.active.image.recent ≠ [] := by
    intro empty
    have same := money.matched.2
    cases recent : tip.path.image.recent with
    | nil => exact modern (by simp only [recent])
    | cons =>
      simp [Image.phase,empty,recent,RetainedCore.Edge.after,RetainedCore.Phase.ConsensusEq] at same
  obtain ⟨_,out,_,_⟩ := money.readback
  exact ⟨crossed,out.activation crossed⟩

theorem SelectorMoneyInputs.serve {m params boundary recipes deterministic e check replay installed ss line invocation live origin s}
    (input : @SelectorMoneyInputs m params boundary recipes deterministic e check replay installed ss line invocation live origin s)
    (chosen : e.action = some check) (initial : live s) :
    ServedSelection e replay installed ss line invocation (ticket ss.book input.tip) input.budget s
      (SelectorMoneyResult boundary recipes deterministic e check replay ss input.tip input.budget input.host input.demand origin s) := by
  obtain ⟨_,served⟩ := publish_recorded_money e replay input.command input.domain input.owner rfl input.operatorRoom
    input.budgetRoom input.cover input.ready input.noConflict input.actionMode input.effects input.registered
    input.sources input.retained initial input.output input.laws input.current input.eligibleSpines input.policy.safety
  have published := input.policy.settle chosen (post := fun result t =>
    ReportOrigin e replay ss replay.controller.active ∧
    PublicationDispatch m (e.validators (ss.book.current.generation + input.budget)) ss.book input.tip s input.demand result t ∧
    (∀ axis, administrationAt ss.book input.tip result.progress axis + input.demand (.work axis) ≤ input.host (.work axis)) ∧
    SourceSpine m recipes replay.controller.active result.book.current.active ∧
    (∃ out : SelectedReadback boundary result.book.current.session result.book.current.active,
      PublicationReplay (e.validators (ss.book.current.generation + input.budget)) ss.book (ticket ss.book input.tip)
        result input.current out ∧ ImageAccounting boundary result.book.current.active.image out.live) ∧
    ∀ other ∈ eligible ss.book, ∃ live, ImageAccounting boundary other.path.image live)
    (served.weaken fun _ _ ⟨r,t,ran,same,ok,origin,dispatch,work,clean,source,back,eligible⟩ =>
      ⟨r,t,ran,same,ok,⟨origin,dispatch,work,source,back,eligible⟩,clean⟩)
  apply published.weaken
  rintro next _ ⟨r,t,ran,same,ok,⟨origin,dispatch,work,source,back,eligible⟩,settled⟩
  obtain ⟨tip,_,_,nominated,_,_,_,_,matched,_⟩ := publishIO ran ok
  cases Except.ok.inj (nominated.symm.trans input.domain.nominated)
  exact ⟨r,t,ran,same,ok,⟨origin,dispatch,work,matched,source,⟨input.current,back⟩,eligible,settled⟩⟩

/-- Earlier real turns may stage/check a contender and save its ticket. The
last measured line supplies only the command and source/environment inputs.
The EOF duties concern the actual ref reads after spool cleanup. -/
structure SelectorMoneyFrame {m params} (boundary : Boundary m params) (recipes : SourcePlan)
    (deterministic : Prop) (target : Tip → Prop) (check : NU8Acceptance.ActionCheck) (setup : ReplaySetup) (replay : Replay)
    (modern : NU8Acceptance.Providers) (stream : Frames.Reader) (installed : IO.Ref NU8Selection.Session)
    (live : World → Prop) (startAt : World) where
  invocation : Nat
  startCommand : World
  readAt : World
  lineAt : World
  state : NU8Selection.Session
  line : String
  lead : SelectorLead (NU8Selection.serveIteration replay installed setup.providers modern
    (some check) id (fun _ => none) none stream) 1 startAt invocation startCommand
  readState : (installed.get : IO _) startCommand = .ok state readAt
  readLine : stream.readMeasured readAt = .ok (.line line (line.utf8ByteSize + 1)) lineAt
  refs : NU8AttemptCapacity.References live
  initial : live lineAt
  supply : ∀ attempts w, AttemptSpoolOpened attempts lineAt w → live w →
    ∃ input : SelectorMoneyInputs boundary recipes deterministic ⟨setup.providers,modern,some check,attempts,none⟩
      check replay installed state line invocation live startAt w, target input.tip
  dispose : ∀ attempts w next z, AttemptSpoolOpened attempts lineAt w →
    servedPublication ⟨setup.providers,modern,some check,attempts,none⟩ replay installed state line invocation w = .ok next z →
    At (discardSpool attempts) z (fun _ => ReadThroughEOF installed stream next)

/-- The actual installed session at worker EOF carries raw-genesis and
full-action historical provenance, and accounting for its own published
image and its eligible contenders at the entered command. -/
def ReturnedSelectorMoney {options startup profileBytes raw height live m params}
    (opening : WorkerOpening options startup profileBytes raw (some height) live)
    (lines : Nat → String) (boundary : Boundary m params) (recipes : SourcePlan)
    (deterministic : Prop) (target : Tip → Prop) (check : NU8Acceptance.ActionCheck)
    (returned : NU8Selection.Session) : Prop :=
  ∃ (setup : ReplaySetup) (replay : Replay) (modern : NU8Acceptance.Providers)
    (attempts : Report.Attempts) (installed : IO.Ref NU8Selection.Session) (stream : Frames.Reader)
    (session : Nat) (batch : Option NU8BatchOwner.Handle) (atAlloc startAt : World),
    opening.Established setup ∧
    setup.providers.execution = some (.local .modern) ∧
    (Endpoint.mk setup.providers modern (some check) attempts none).receiptMode = .actionFull true ∧
    HistoricalReplay m (.actionFull true) setup lines replay ∧
    LocalHeader.GenesisSource setup.deployment raw replay.initial ∧ SelectedPrefixParent replay.controller.active ∧
    replay.controller.active.records ≠ [] ∧
    (IO.mkRef (selectorInitial replay session batch) : IO _) atAlloc = .ok installed startAt ∧
    ∃ (frame : SelectorMoneyFrame boundary recipes deterministic target check setup replay modern stream installed live startAt)
      (entry : World) (supply : SelectorMoneyInputs boundary recipes deterministic
        ⟨setup.providers,modern,some check,attempts,none⟩ check replay installed frame.state frame.line frame.invocation live startAt entry)
      (result : Result) (publishedAt : World),
      AttemptSpoolOpened attempts frame.lineAt entry ∧
      (∃ servedAt cleanedAt,
        servedPublication ⟨setup.providers,modern,some check,attempts,none⟩ replay installed frame.state
          frame.line frame.invocation entry = .ok returned servedAt ∧
        discardSpool attempts servedAt = .ok () cleanedAt ∧ ReadThroughEOF installed stream returned cleanedAt) ∧
      publishM ((Endpoint.mk setup.providers modern (some check) attempts none).validators
        (frame.state.book.current.generation + supply.budget)) frame.state.book (ticket frame.state.book supply.tip) entry =
        .ok result publishedAt ∧
      returned = {frame.state with book := result.book, saved := none} ∧ result.status = .published ∧ target supply.tip ∧
      SelectorMoneyResult boundary recipes deterministic ⟨setup.providers,modern,some check,attempts,none⟩
        check replay frame.state supply.tip supply.budget supply.host supply.demand startAt entry result publishedAt

theorem ReturnedSelectorMoney.provenance {options startup profileBytes raw height live m params opening lines
    boundary recipes deterministic target check returned}
    (money : @ReturnedSelectorMoney options startup profileBytes raw height live m params
      opening lines boundary recipes deterministic target check returned) :
    ∃ (setup : ReplaySetup) (replay : Replay), HistoricalReplay m (.actionFull true) setup lines replay ∧
      LocalHeader.GenesisSource setup.deployment raw replay.initial ∧
      SelectedPrefixParent replay.controller.active ∧ replay.controller.active.records ≠ [] := by
  obtain ⟨setup,replay,_,_,_,_,_,_,_,_,_,_,_,history,genesis,parent,nonempty,_⟩ := money
  exact ⟨setup,replay,history,genesis,parent,nonempty⟩

theorem ReturnedSelectorMoney.accounting {options startup profileBytes raw height live m params opening lines
    boundary recipes deterministic target check returned}
    (money : @ReturnedSelectorMoney options startup profileBytes raw height live m params
      opening lines boundary recipes deterministic target check returned) :
    ∃ inventory, ImageAccounting boundary returned.book.current.active.image inventory := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,publication⟩ := money
  obtain ⟨_,_,_,_,_,_,_,_,rfl,_,_,money⟩ := publication
  obtain ⟨_,out,_,accounting⟩ := money.readback
  exact ⟨out.live,accounting⟩

/-- Requesting a modern nominated contender derives activation on the actual
session returned at EOF, not merely on the staged contender. -/
theorem ReturnedSelectorMoney.activation {options startup profileBytes raw height live m params opening lines
    boundary recipes deterministic check returned}
    (money : @ReturnedSelectorMoney options startup profileBytes raw height live m params
      opening lines boundary recipes deterministic (fun tip => tip.path.image.recent ≠ []) check returned) :
    returned.book.current.active.image.recent ≠ [] ∧ AtActivation returned.book.current.active.image.past := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,publication⟩ := money
  obtain ⟨_,_,_,_,_,_,_,_,rfl,_,modern,money⟩ := publication
  exact money.activation modern

private theorem reached_history {options startup profileBytes raw height live m lines setup replay check}
    {opening : WorkerOpening options startup profileBytes raw (some height) live}
    (source : opening.Replayed m lines setup replay) (chosen : options.authorization.action = some check)
    (nonzero : 0 < opening.admission.last) :
    HistoricalReplay m (.actionFull true) setup lines replay ∧ replay.controller.active.records ≠ [] := by
  obtain ⟨established,history,_,_⟩ := source
  have selected : HistoricalReplay m (.actionFull true) setup lines replay := by
    simpa [historicalReceiptMode,chosen,NU8Acceptance.historicalAction,
      Zcash.Validation.Historical.Ironwood.ProofMode.receiptMode,established.2.1] using history
  obtain ⟨a,admitted,_,_,cut⟩ := established.2.2.1.admission
  cases Except.ok.inj (admitted.symm.trans opening.admitted)
  refine ⟨selected,?_⟩
  have rootOfEmpty : ∀ {edges path}, Branch.Suffix ⟨setup.initial,[]⟩ edges path →
      path.records = [] → path.state = setup.initial := by
    intro _ _ suffix empty
    cases suffix with
    | here => rfl
    | next _ => cases empty
  intro empty
  have zero := established.2.2.1.coordinates.1
  have eq := rootOfEmpty selected.spine.suffix empty
  have impossible := zero.symm.trans ((congrArg (·.height) eq).symm.trans
    (selected.spine.height.trans (selected.cut.trans cut)))
  exact (Nat.ne_of_gt nonzero) impossible.symm

/-- Run the real selected worker to EOF. The last line is proved from its
reached source itinerary and `publish_recorded_money`, not a supplied
successful operation or an assumed monetary final read. -/
theorem selector_worker_local_money {options paths height s m params lines startup profileBytes raw live recipes deterministic target check}
    {boundary : Boundary m params}
    (opening : WorkerOpening options startup profileBytes raw (some height) live)
    (data : opening.Prefix m lines paths)
    (services : SelectorWorkerServices opening paths s)
    (localConfig : startup.config = .local .modern)
    (chosen : options.authorization.action = some check)
    (nonzero : 0 < opening.admission.last)
    (reports : ∀ setup replay, opening.Replayed m lines setup replay →
      ∀ session batch modern stream t, services.opened session batch modern stream t →
      let initial := selectorInitial replay session batch
      At (selectorStartupReport replay initial setup.providers) t (fun _ => services.opened session batch modern stream) ∧
        ∀ u, services.opened session batch modern stream u → At (IO.mkRef initial) u (fun installed z =>
          Nonempty (SelectorMoneyFrame boundary recipes deterministic target check setup replay modern stream installed live z))) :
    At (NU8Selection.runWorker options paths height id (fun _ => none)) s (fun returned _ =>
      ReturnedSelectorMoney opening lines boundary recipes deterministic target check returned) := by
  apply selector_worker_local_complete opening data services
  intro setup replay source session batch modern stream t opened
  obtain ⟨printed,allocate⟩ := reports setup replay source session batch modern stream t opened
  obtain ⟨history,nonempty⟩ := reached_history source chosen nonzero
  refine ⟨printed,?_⟩
  intro u hu
  obtain ⟨installed,z,allocated,⟨frame⟩⟩ := allocate u hu
  refine ⟨installed,z,allocated,?_⟩
  rw [chosen]
  apply frame.lead.finish
  refine SelectorFrames.lastPublication frame.readState frame.readLine frame.refs frame.initial ?_ frame.dispose
  intro attempts w openedSpool hw
  obtain ⟨input,met⟩ := frame.supply attempts w openedSpool hw
  obtain ⟨next,servedAt,served,result,publishedAt,ran,same,ok,money⟩ := input.serve rfl hw
  obtain ⟨⟨⟩,cleanedAt,cleaned,eof⟩ := frame.dispose attempts w next servedAt openedSpool served
  have execution := source.1.1.trans (congrArg some localConfig)
  have receiptMode : (Endpoint.mk setup.providers modern (some check) attempts none).receiptMode = .actionFull true := by
    simp [Endpoint.receiptMode,Endpoint.localSprout,historicalReceiptMode,execution,source.1.2.1,
      NU8Acceptance.historicalAction,Zcash.Validation.Historical.Ironwood.ProofMode.receiptMode]
  exact ⟨next,servedAt,served,setup,replay,modern,attempts,installed,stream,session,batch,u,z,source.1,
    execution,receiptMode,history,source.2.2.1,source.2.2.2,nonempty,allocated,
    frame,w,input,result,publishedAt,openedSpool,⟨servedAt,cleanedAt,served,cleaned,eof⟩,ran,same,ok,met,money⟩

end Zcash.Runtime.NU8Capacity.Selection
